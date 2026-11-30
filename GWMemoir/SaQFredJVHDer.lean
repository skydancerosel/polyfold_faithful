import GWMemoir.SaQFredJVHOp

/-!
# The derivative pair of `Â` with the hat gluing, Prop 4.12 (2)–(3)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2)–(3)
(pp. 106–107, 168–170) for the operator `Â` of `SaQFredJVHOp.lean`.

The pair map `saQJVD_pairMap` of `SaQFredJVDPair.lean` is
`(a, u, û, (g⁺, g⁻)) ↦ (DL^x_a(u) û · g⁺, DL^y_a(u) û · g⁻)`.  Here it is composed with the hat
gluing `(η⁺, η⁻) ↦ (f(a, η), f^y(a, η))` of `SaQFredJVHHat.lean`:

* `saQJVH_GD`: `((u, û), η) ↦ ((u, û), (f(a, η), f^y(a, η)))`.
* **`saQJVH_Bhat`, `saQJVH_Bhat_disk`**: `(a, u, û, η) ↦ (DL^x_a(u) û · f(a, η),
  DL^y_a(u) û · f^y(a, η))` is sc-smooth on the disk `{|a| < 1/2}`, with these level maps, and at
  `a = 0` it is `(DL(u⁺) û · η⁺, DL(u⁻) û · η⁻)` built from the neck blocks.
* **`saQJVH_prop412_three`**: Prop 4.12 (3) for these maps: one `ρ` for all section atlases and
  all `a ∈ ℂ`, `‖B̂(a, u, û, η) - B̂(a, u₀, û, η)‖ ≤ ε ‖û‖ ‖η‖` on both halves, from
  `saQJVD_prop412_three_disk` and the uniform bound (5.64) of the hat gluing.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. `((u, û), η) ↦ ((u, û), (f(a, η), f^y(a, η)))` -/

section GD

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

local notation "Bk" => blocks A δ h0 hmono
local notation "GS" => saQJVB_GS δ h0 hmono E
local notation "PB" => saQJVD_PB δ h0 hmono A

/-- **`((u, û), η) ↦ ((u, û), (f(a, η), f^y(a, η)))`** on `(blocks ⊕ blocks) ⊕ (F ⊕ F)`. -/
def saQJVH_GD (a : ℂ) : ScOperator PB PB :=
  (inlSc ((Bk).prod Bk) ((GS).prod GS)).comp (fstSc ((Bk).prod Bk) ((GS).prod GS)) +
    (inrSc ((Bk).prod Bk) ((GS).prod GS)).comp
      ((saQJVH_PF δ h0 hmono a).comp (sndSc ((Bk).prod Bk) ((GS).prod GS)))

theorem saQJVH_isScFam_GD (n : ℕ) :
    IsScFam n ℂ PB PB (ballπ (ContinuousLinearMap.id ℝ ℂ)) (saQJVH_GD δ h0 hmono A) :=
  (isScFam_const n _ _).add
    ((((saQJVH_isScFam_fX δ h0 hmono isCutoff_stdCutoff n).sandwich _ _).add
      ((saQJVH_isScFam_fY δ h0 hmono isCutoff_stdCutoff n).sandwich _ _)).sandwich _ _)

variable {δ h0 hmono A}

lemma saQJVH_GD_apply (a : ℂ) (m : ℕ) (x : (PB) m) :
    saQJVH_GD δ h0 hmono A a m x =
      ((x.1, (saQJVH_fX δ h0 hmono isCutoff_stdCutoff a m x.2,
        saQJVH_fY δ h0 hmono isCutoff_stdCutoff a m x.2)) : (PB) m) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change x.1 + 0 = x.1; rw [add_zero]
  · change (0 : (GS) m) + (saQJVH_fX δ h0 hmono isCutoff_stdCutoff a m x.2 + 0) = _
    rw [zero_add, add_zero]
  · change (0 : (GS) m) + (0 + saQJVH_fY δ h0 hmono isCutoff_stdCutoff a m x.2) = _
    rw [zero_add, zero_add]

end GD

/-! ## 2. The derivative pair on the disk and Prop 4.12 (3) -/

section Bhat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

local notation "PB" => saQJVD_PB δ h0 hmono A
local notation "Z2" => Zs δ h0 hmono 2
local notation "fXs" => saQJVH_fX δ h0 hmono isCutoff_stdCutoff
local notation "fYs" => saQJVH_fY δ h0 hmono isCutoff_stdCutoff

/-- **The derivative pair of `Â`, row `k`**:
`(a, u, û, η) ↦ (DL^x_a(u) û · f(a, η), DL^y_a(u) û · f^y(a, η))`. -/
def saQJVH_Bhat : ((ScBanach.const ℂ).prod PB) 0 → ((Z2).prod Z2) 0 :=
  saQJVD_pairMap J q δ h0 hmono k A ∘ saQJVH_parFam (saQJVH_GD δ h0 hmono A)

/-- **The derivative pair of `Â` on the disk**: sc-smooth on
`{|a| < 1/2} ⊕ ((blocks ⊕ blocks) ⊕ (F ⊕ F))`; inside the disk its level-`m` map is
`(DL^x_a(u) û · f(a, η), DL^y_a(u) û · f^y(a, η))` with the extended gluings, and at `a = 0` it is
`(DL(u⁺) û · η⁺, DL(u⁻) û · η⁻)`, built from the neck blocks. -/
theorem saQJVH_Bhat_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod PB) 0 | ‖x.1‖ < 1 / 2}
      (saQJVH_Bhat J q δ h0 hmono k A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod PB) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVH_Bhat J q δ h0 hmono k A) m x =
        ((saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1.1 x.2.1.2 (fXs x.1 m x.2.2),
          saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1.1 x.2.1.2 (fYs x.1 m x.2.2)) : ((Z2).prod Z2) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod PB) m), x.1 = 0 →
      levelMap (saQJVH_Bhat J q δ h0 hmono k A) m x =
        ((saQJV_dL J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l))
            x.2.1.1 x.2.1.2 x.2.2.1,
          saQJV_dL J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
            x.2.1.1 x.2.1.2 x.2.2.2) : ((Z2).prod Z2) m) := by
  obtain ⟨hs, -, -, hl⟩ := saQJVD_pair_disk J q δ h0 hmono k A
  obtain ⟨hc, hcl⟩ := saQJVH_comp_disk (saQJVH_isScFam_GD δ h0 hmono A) hs
  have hlev : ∀ m (x : ((ScBanach.const ℂ).prod PB) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVH_Bhat J q δ h0 hmono k A) m x =
        ((saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1.1 x.2.1.2 (fXs x.1 m x.2.2),
          saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1.1 x.2.1.2 (fYs x.1 m x.2.2)) : ((Z2).prod Z2) m) := by
    intro m x hx
    rw [saQJVH_Bhat, hcl m x hx, saQJVH_GD_apply]
    exact hl m (_, ((_, _), (_, _))) hx
  refine ⟨hc, hlev, fun m x hx => ?_⟩
  have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
  rw [hlev m x hx']
  have hX : (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) =
      fun l => neckWL δ h0 hmono m (glNodeX A, l) :=
    funext fun l => saQJVD_cutXF_lvl_of_not δ h0 hmono m A (hx ▸ saQJVD_zero_not_mem) l
  have hY : (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) =
      fun l => neckWL δ h0 hmono m (glNodeY A, l) :=
    funext fun l => saQJVD_cutYF_lvl_of_not δ h0 hmono m A (hx ▸ saQJVD_zero_not_mem) l
  rw [hX, hY, hx, saQJVH_fX_zero, saQJVH_fY_zero]

variable (m : ℕ)

/-- **Prop 4.12 (3) for the derivative pair of `Â`, both halves**: for every `ρ₀` and `ε > 0`
there is `ρ > 0` such that for every section atlas, every `a ∈ ℂ` (in particular every
`a ∈ B_{1/2}`, `a = 0` included), every `u₀` with `‖u₀‖ ≤ ρ₀`, every `u` with `‖u - u₀‖ < ρ` on
level `m`, every `û` and every `η = (η⁺, η⁻)`,
`‖[DL^x_a(u) û - DL^x_a(u₀) û] f(a, η)‖ ≤ ε ‖û‖ ‖η‖`, and the same for the `y` half with
`f^y(a, η)`. -/
theorem saQJVH_prop412_three (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ),
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      ∀ (û : (blocks A δ h0 hmono) m)
        (η : ((saQJVB_GS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)) m),
        ‖(saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u û -
            saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u₀ û)
            (fXs a m η)‖ ≤ ε * ‖û‖ * ‖η‖ ∧
        ‖(saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u û -
            saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u₀ û)
            (fYs a m η)‖ ≤ ε * ‖û‖ * ‖η‖ := by
  obtain ⟨C, hC, hf⟩ := saQJVH_f_unif (E := E) (δ := δ) (h0 := h0) (hmono := hmono)
    (hβ := isCutoff_stdCutoff) m
  have hK : 0 < C + 1 := by linarith
  obtain ⟨ρ, hρ, h⟩ :=
    saQJVD_prop412_three_disk J q δ h0 hmono m k ρ₀ (ε / (C + 1)) (div_pos hε hK)
  refine ⟨ρ, hρ, fun A a u₀ u hu₀ hu û η => ⟨?_, ?_⟩⟩
  · have hg : ‖fXs a m η‖ ≤ (C + 1) * ‖η‖ :=
      (hf a η).1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    calc _ ≤ ε / (C + 1) * ‖û‖ * ‖fXs a m η‖ := (h A a u₀ u hu₀ hu û _).1
      _ ≤ ε / (C + 1) * ‖û‖ * ((C + 1) * ‖η‖) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = ε * ‖û‖ * ‖η‖ := by field_simp
  · have hg : ‖fYs a m η‖ ≤ (C + 1) * ‖η‖ :=
      (hf a η).2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    calc _ ≤ ε / (C + 1) * ‖û‖ * ‖fYs a m η‖ := (h A a u₀ u hu₀ hu û _).2
      _ ≤ ε / (C + 1) * ‖û‖ * ((C + 1) * ‖η‖) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = ε * ‖û‖ * ‖η‖ := by field_simp

end Bhat

end GWMemoir
