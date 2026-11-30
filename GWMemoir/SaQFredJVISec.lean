import GWMemoir.SaQFredJVIFull

/-!
# `Â` on the whole surface and its derivative, on the section scale `H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the map `Â(a, u, η)`
(p. 106) and Prop 4.12 (1)–(3) (pp. 107, 165–170), with `u, û` in the memoir's domain, the
space of sections `H^{3,δ₀}_c`.

The tuples of local representatives of sections form the sub-scale `sectionSc A δ h0 hmono hS`
of the block scale, with the inclusion `saQJVC_secIncl`.  Composing the maps of
`SaQFredJVIFull.lean` with it (`saQJVC_parOp`):

* `saQJVI_inclF`, `saQJVI_inclF1`, `saQJVI_inclFD`: `(u, η) ↦ (ι u, η)` and
  `((u, û), η) ↦ ((ι u, ι û), η)`.
* **`saQJVI_fullSec`, `saQJVI_fullSec1`, `saQJVI_fullDSec`**: `Â` for `i = 0, 1` and the
  derivative on `{|a| < 1/2} ⊕ (H^{3,δ₀}_c ⊕ (F^{discs} ⊕ (F ⊕ F)))`, core pieces and neck with
  all rows; sc-smooth on the disk with the level maps of the block-scale maps at `ι u`
  (`saQJVI_fullSec_disk`, `saQJVI_fullSec1_disk`, `saQJVI_fullDSec_disk`).
* **`saQJVI_fullSec_one`**, **`saQJVI_fullDSec_three`**: Prop 4.12 (1), `i = 0, 1`, and (3) on
  the section scale, one `ρ` for all atlases, all density proofs and all `|a| < 1/2`.

The hypothesis `SectionsDense` is met (`saQJVC_sectionsDense_witness`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The inclusions -/

section Incl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (hS : SectionsDense A δ h0 hmono)

local notation "SS" => sectionSc A δ h0 hmono hS
local notation "ι" => saQJVC_secIncl δ h0 hmono hS
local notation "FF" => saQJVI_FF δ h0 hmono A
local notation "FF1" => saQJVI_FF1 δ h0 hmono A

/-- The section domain `H^{3,δ₀}_c ⊕ (F^{discs} ⊕ (F ⊕ F))`. -/
abbrev saQJVI_FS : ScBanach := (SS).prod FF

/-- The section domain for `i = 1`. -/
abbrev saQJVI_FS1 : ScBanach := (SS).prod FF1

/-- The section domain `(H^{3,δ₀}_c ⊕ H^{3,δ₀}_c) ⊕ (F^{discs} ⊕ (F ⊕ F))` of the derivative. -/
abbrev saQJVI_FDS : ScBanach := ((SS).prod SS).prod FF

/-- `(u, η) ↦ (ι u, η)`. -/
def saQJVI_inclF : ScOperator (saQJVI_FS δ h0 hmono hS) (saQJVI_FB δ h0 hmono A) where
  lvl m := (ι m).prodMap (ContinuousLinearMap.id ℝ ((FF) m))
  incl_comm _ _ := rfl

/-- `(u, η) ↦ (ι u, η)`, `i = 1`. -/
def saQJVI_inclF1 : ScOperator (saQJVI_FS1 δ h0 hmono hS) (saQJVI_FB1 δ h0 hmono A) where
  lvl m := (ι m).prodMap (ContinuousLinearMap.id ℝ ((FF1) m))
  incl_comm _ _ := rfl

/-- `((u, û), η) ↦ ((ι u, ι û), η)`. -/
def saQJVI_inclFD : ScOperator (saQJVI_FDS δ h0 hmono hS) (saQJVI_FD δ h0 hmono A) where
  lvl m := ((ι m).prodMap (ι m)).prodMap (ContinuousLinearMap.id ℝ ((FF) m))
  incl_comm _ _ := rfl

end Incl

/-! ## 2. The maps on the section scale -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))
  (hS : SectionsDense A δ h0 hmono)

local notation "ι" => saQJVC_secIncl δ h0 hmono hS
local notation "FS" => saQJVI_FS δ h0 hmono hS
local notation "FS1" => saQJVI_FS1 δ h0 hmono hS
local notation "FDS" => saQJVI_FDS δ h0 hmono hS

/-- **`Â` on the whole surface on the section scale, `i = 0`.** -/
def saQJVI_fullSec : ((ScBanach.const ℂ).prod FS) 0 → (saQJVI_FR δ h0 hmono A) 0 :=
  saQJVI_full J q δ h0 hmono A ∘ saQJVC_parOp (saQJVI_inclF δ h0 hmono hS) 0

/-- **`Â` on the whole surface on the section scale, `i = 1`.** -/
def saQJVI_fullSec1 : ((ScBanach.const ℂ).prod FS1) 0 → (saQJVI_FR1 δ h0 hmono A) 0 :=
  saQJVI_full1 J q δ h0 hmono A ∘ saQJVC_parOp (saQJVI_inclF1 δ h0 hmono hS) 0

/-- **The derivative on the whole surface on the section scale.** -/
def saQJVI_fullDSec : ((ScBanach.const ℂ).prod FDS) 0 → (saQJVI_FR δ h0 hmono A) 0 :=
  saQJVI_fullD J q δ h0 hmono A ∘ saQJVC_parOp (saQJVI_inclFD δ h0 hmono hS) 0

/-- **`Â` on the section scale, `i = 0`**: sc-smooth on
`{|a| < 1/2} ⊕ (H^{3,δ₀}_c ⊕ (F^{discs} ⊕ (F ⊕ F)))`, and on every level its level map is that
of `saQJVI_full` at `(a, ι u, η)`, given explicitly by `saQJVI_full_disk`. -/
theorem saQJVI_fullSec_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod FS) 0 | ‖x.1‖ < 1 / 2}
      (saQJVI_fullSec J q δ h0 hmono A hS) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod FS) m),
      levelMap (saQJVI_fullSec J q δ h0 hmono A hS) m x =
        levelMap (saQJVI_full J q δ h0 hmono A) m
          ((x.1, (ι m x.2.1, x.2.2)) : ((ScBanach.const ℂ).prod (saQJVI_FB δ h0 hmono A)) m) :=
  ⟨saQJVC_restrictDisk_isScSmooth _ (saQJVI_full_disk J q δ h0 hmono A).1,
    fun m x => saQJVC_levelMap_restrict _ _ m x⟩

/-- **`Â` on the section scale, `i = 1`.** -/
theorem saQJVI_fullSec1_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod FS1) 0 | ‖x.1‖ < 1 / 2}
      (saQJVI_fullSec1 J q δ h0 hmono A hS) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod FS1) m),
      levelMap (saQJVI_fullSec1 J q δ h0 hmono A hS) m x =
        levelMap (saQJVI_full1 J q δ h0 hmono A) m
          ((x.1, (ι m x.2.1, x.2.2)) : ((ScBanach.const ℂ).prod (saQJVI_FB1 δ h0 hmono A)) m) :=
  ⟨saQJVC_restrictDisk_isScSmooth _ (saQJVI_full1_disk J q δ h0 hmono A).1,
    fun m x => saQJVC_levelMap_restrict _ _ m x⟩

/-- **The derivative on the section scale**: sc-smooth on
`{|a| < 1/2} ⊕ ((H^{3,δ₀}_c ⊕ H^{3,δ₀}_c) ⊕ (F^{discs} ⊕ (F ⊕ F)))`, with the level maps of
`saQJVI_fullD` at `(a, (ι u, ι û), η)`, given explicitly by `saQJVI_fullD_disk`. -/
theorem saQJVI_fullDSec_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod FDS) 0 | ‖x.1‖ < 1 / 2}
      (saQJVI_fullDSec J q δ h0 hmono A hS) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod FDS) m),
      levelMap (saQJVI_fullDSec J q δ h0 hmono A hS) m x =
        levelMap (saQJVI_fullD J q δ h0 hmono A) m
          ((x.1, ((ι m x.2.1.1, ι m x.2.1.2), x.2.2)) :
            ((ScBanach.const ℂ).prod (saQJVI_FD δ h0 hmono A)) m) :=
  ⟨saQJVC_restrictDisk_isScSmooth _ (saQJVI_fullD_disk J q δ h0 hmono A).1,
    fun m x => saQJVC_levelMap_restrict _ _ m x⟩

end Main

/-! ## 3. Prop 4.12 (1) and (3) on the section scale -/

section Est

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ)

/-- **Prop 4.12 (1) on the section scale, whole surface, `i = 0, 1`**: given a level `m`, a
bound `ρ₀` and `ε > 0`, there is `ρ > 0` such that for every section atlas, every density proof,
every `a` with `|a| < 1/2` and all `u₀, u ∈ H^{3+m,δ_m}_c` with `‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < ρ`,
`‖Â(a, u, η) - Â(a, u₀, η)‖ ≤ ε ‖η‖` for every `η = (ζ, (η⁺, η⁻))`, resp. with `F¹`. -/
theorem saQJVI_fullSec_one (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (hS : SectionsDense A δ h0 hmono)
      (a : ℂ), ‖a‖ < 1 / 2 →
      ∀ u₀ u : (sectionSc A δ h0 hmono hS) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      (∀ η : (saQJVI_FF δ h0 hmono A) m,
        ‖levelMap (saQJVI_fullSec J q δ h0 hmono A hS) m
              ((a, (u, η)) : ((ScBanach.const ℂ).prod (saQJVI_FS δ h0 hmono hS)) m) -
            levelMap (saQJVI_fullSec J q δ h0 hmono A hS) m
              ((a, (u₀, η)) : ((ScBanach.const ℂ).prod (saQJVI_FS δ h0 hmono hS)) m)‖ ≤
          ε * ‖η‖) ∧
      (∀ η : (saQJVI_FF1 δ h0 hmono A) m,
        ‖levelMap (saQJVI_fullSec1 J q δ h0 hmono A hS) m
              ((a, (u, η)) : ((ScBanach.const ℂ).prod (saQJVI_FS1 δ h0 hmono hS)) m) -
            levelMap (saQJVI_fullSec1 J q δ h0 hmono A hS) m
              ((a, (u₀, η)) : ((ScBanach.const ℂ).prod (saQJVI_FS1 δ h0 hmono hS)) m)‖ ≤
          ε * ‖η‖) := by
  obtain ⟨ρ, hρ, h⟩ := saQJVI_full_one J q δ h0 hmono m ρ₀ ε hε
  refine ⟨ρ, hρ, fun A hS a ha u₀ u hu₀ hu => ?_⟩
  have hu₀' : ‖saQJVC_secIncl δ h0 hmono hS m u₀‖ ≤ ρ₀ := hu₀
  have hu' : ‖saQJVC_secIncl δ h0 hmono hS m u - saQJVC_secIncl δ h0 hmono hS m u₀‖ < ρ := by
    rw [← map_sub]; exact hu
  obtain ⟨h1, h2⟩ := h A a ha _ _ hu₀' hu'
  refine ⟨fun η => ?_, fun η => ?_⟩
  · rw [(saQJVI_fullSec_disk J q δ h0 hmono A hS).2, (saQJVI_fullSec_disk J q δ h0 hmono A hS).2]
    exact h1 η
  · rw [(saQJVI_fullSec1_disk J q δ h0 hmono A hS).2,
      (saQJVI_fullSec1_disk J q δ h0 hmono A hS).2]
    exact h2 η

/-- **Prop 4.12 (3) on the section scale, whole surface**: given a level `m`, a bound `ρ₀` and
`ε > 0`, there is `ρ > 0` such that for every section atlas, every density proof, every `a` with
`|a| < 1/2`, all `u₀, u ∈ H^{3+m,δ_m}_c` with `‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < ρ`, every
`û ∈ H^{3+m,δ_m}_c` and every `η`, `‖B̂(a, u, û, η) - B̂(a, u₀, û, η)‖ ≤ ε ‖û‖ ‖η‖`. -/
theorem saQJVI_fullDSec_three (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (hS : SectionsDense A δ h0 hmono)
      (a : ℂ), ‖a‖ < 1 / 2 →
      ∀ u₀ u : (sectionSc A δ h0 hmono hS) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      ∀ (û : (sectionSc A δ h0 hmono hS) m) (η : (saQJVI_FF δ h0 hmono A) m),
        ‖levelMap (saQJVI_fullDSec J q δ h0 hmono A hS) m
              ((a, ((u, û), η)) : ((ScBanach.const ℂ).prod (saQJVI_FDS δ h0 hmono hS)) m) -
            levelMap (saQJVI_fullDSec J q δ h0 hmono A hS) m
              ((a, ((u₀, û), η)) : ((ScBanach.const ℂ).prod (saQJVI_FDS δ h0 hmono hS)) m)‖ ≤
          ε * ‖û‖ * ‖η‖ := by
  obtain ⟨ρ, hρ, h⟩ := saQJVI_full_three J q δ h0 hmono m ρ₀ ε hε
  refine ⟨ρ, hρ, fun A hS a ha u₀ u hu₀ hu û η => ?_⟩
  have hu₀' : ‖saQJVC_secIncl δ h0 hmono hS m u₀‖ ≤ ρ₀ := hu₀
  have hu' : ‖saQJVC_secIncl δ h0 hmono hS m u - saQJVC_secIncl δ h0 hmono hS m u₀‖ < ρ := by
    rw [← map_sub]; exact hu
  have hû : ‖saQJVC_secIncl δ h0 hmono hS m û‖ = ‖û‖ := rfl
  rw [(saQJVI_fullDSec_disk J q δ h0 hmono A hS).2, (saQJVI_fullDSec_disk J q δ h0 hmono A hS).2,
    ← hû]
  exact h A a ha _ _ hu₀' hu' _ η

end Est

end GWMemoir
