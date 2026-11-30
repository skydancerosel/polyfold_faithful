import GWMemoir.SaQFredJVHHat

/-!
# The operator `Â(a, u, η) = (A(g(a, u)) f(a, η), A(g^y(a, u)) f^y(a, η))` on the disk

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the map
`Â : B_{1/2} ⊕ E^{(N)} ⊕ F^{(K)} → F^{(M)}` (p. 106), (5.61)–(5.63) and Prop 4.12 (1)
(pp. 107, 165–168).

The memoir writes the solution of (5.61) as `ξ⁺ = A(g(a, u)) · f(a, η)`, with `g(a, u)` the
cut-off gluing (5.63) and `f(a, η) = (β_a/γ_a) ⊕̂_a η` the hat gluing (5.62), and the same for
`ξ⁻`.  The pair maps of `SaQFredJVFPair.lean` are `(a, u, (g⁺, g⁻)) ↦ (A(g(a, u)) g⁺,
A(g^y(a, u)) g⁻)`; here they are composed with the hat gluing of `SaQFredJVHHat.lean`:

* `saQJVH_parFam`, `saQJVH_parFam_disk`: for a family `T` in the class `IsScFam n` for every
  `n`, `(a, x) ↦ (a, T(a) x)` is sc-smooth on `{|a| < 1/2} ⊕ X`.
* `saQJVH_GF`, `saQJVH_GF1`: `(u, η) ↦ (u, (f(a, η), f^y(a, η)))` on `blocks ⊕ (F ⊕ F)`, resp.
  `blocks ⊕ (F¹ ⊕ F¹)`.
* **`saQJVH_Ahat`, `saQJVH_Ahat1`** (one row `k`) and **`saQJVH_rowsAhat`,
  `saQJVH_rowsAhat1`** (all rows): `Â` for `i = 0, 1`, sc-smooth on the disk `{|a| < 1/2}`,
  with the level maps `(L^x_a(u) f(a, η), L^y_a(u) f^y(a, η))` and, at `a = 0`, the memoir's
  `Â(0, u, η) = (A(u⁺) η⁺, A(u⁻) η⁻)` (`saQJVH_Ahat_disk`, `saQJVH_Ahat1_disk`,
  `saQJVH_rowsAhat_disk`, `saQJVH_rowsAhat1_disk`).
* **`saQJVH_bundle_isScSmooth`**: the bundle map `((a, u), η) ↦ ((a, u), Â(a, u, η))` is
  sc-smooth on the disk.
* **`saQJVH_prop412_one`**: Prop 4.12 (1) for `Â`, `i = 0, 1`: one `ρ` for all section atlases,
  all rows and all `|a| < 1/2`, from the estimate of `SaQFredJVGRows.lean` and the uniform bound
  (5.64) of the hat gluing.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. `(a, x) ↦ (a, T(a) x)` -/

section Par

variable {X Y : ScBanach}

/-- `(a, x) ↦ (a, T(a) x)`. -/
def saQJVH_parFam (T : ℂ → ScOperator X Y) :
    ((ScBanach.const ℂ).prod X) 0 → ((ScBanach.const ℂ).prod Y) 0 :=
  scPair (ScBanach.prodFstOp (ScBanach.const ℂ) X 0) (famMap T)

/-- **`(a, x) ↦ (a, T(a) x)` is sc-smooth on the disk** for a family in the class `IsScFam n`
for every `n`, with level maps `(a, x) ↦ (a, T(a) x)`. -/
theorem saQJVH_parFam_disk {T : ℂ → ScOperator X Y}
    (hT : ∀ n, IsScFam n ℂ X Y (ballπ (ContinuousLinearMap.id ℝ ℂ)) T) :
    IsScSmooth {x : ((ScBanach.const ℂ).prod X) 0 | ‖x.1‖ < 1 / 2} (saQJVH_parFam T) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod X) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVH_parFam T) m x = ((x.1, T x.1 m x.2) : ((ScBanach.const ℂ).prod Y) m) := by
  have hU := saQJVC_isScDomain_disk X
  have h1 := (ScBanach.prodFstOp (ScBanach.const ℂ) X).isScSmooth hU
  have h2 : IsScSmooth {x : ((ScBanach.const ℂ).prod X) 0 | ‖x.1‖ < 1 / 2} (famMap T) :=
    fun n => (hT n).isSck (isOpen_ballπ _)
  refine ⟨h1.scPair hU h2, fun m x hx => ?_⟩
  rw [saQJVH_parFam, IsSc0.levelMap_scPair (h1 0).isSc0 (h2 0).isSc0 (saQJVD_mem_lvlSet_disk hx),
    ScOperator.levelMap_eq, Neck.levelMap_famMap]
  rfl

lemma saQJVH_parFam_fst (T : ℂ → ScOperator X Y) (x : ((ScBanach.const ℂ).prod X) 0) :
    (saQJVH_parFam T x).1 = x.1 := rfl

end Par

/-! ## 2. `(u, η) ↦ (u, (f(a, η), f^y(a, η)))` -/

section G

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

local notation "Bk" => blocks A δ h0 hmono
local notation "GS" => saQJVB_GS δ h0 hmono E
local notation "GS1" => saQJVF_GS1 δ h0 hmono E
local notation "LB" => saQJVF_LB δ h0 hmono A
local notation "LB1" => saQJVF_LB1 δ h0 hmono A

/-- `η ↦ (f(a, η), f^y(a, η))` on `F ⊕ F`, with the standard cut-off. -/
def saQJVH_PF (a : ℂ) : ScOperator ((GS).prod GS) ((GS).prod GS) :=
  (inlSc GS GS).comp ((saQJVH_fX δ h0 hmono isCutoff_stdCutoff a).comp (ScOperator.id _)) +
    (inrSc GS GS).comp ((saQJVH_fY δ h0 hmono isCutoff_stdCutoff a).comp (ScOperator.id _))

/-- `η ↦ (f(a, η), f^y(a, η))` on `F¹ ⊕ F¹`. -/
def saQJVH_PF1 (a : ℂ) : ScOperator ((GS1).prod GS1) ((GS1).prod GS1) :=
  (inlSc GS1 GS1).comp ((saQJVH_fX1 δ h0 hmono isCutoff_stdCutoff a).comp (ScOperator.id _)) +
    (inrSc GS1 GS1).comp ((saQJVH_fY1 δ h0 hmono isCutoff_stdCutoff a).comp (ScOperator.id _))

/-- **`(u, η) ↦ (u, (f(a, η), f^y(a, η)))`** on `blocks ⊕ (F ⊕ F)`. -/
def saQJVH_GF (a : ℂ) : ScOperator LB LB :=
  (inlSc Bk ((GS).prod GS)).comp (fstSc Bk ((GS).prod GS)) +
    (inrSc Bk ((GS).prod GS)).comp ((saQJVH_PF δ h0 hmono a).comp (sndSc Bk ((GS).prod GS)))

/-- **`(u, η) ↦ (u, (f(a, η), f^y(a, η)))`** on `blocks ⊕ (F¹ ⊕ F¹)`. -/
def saQJVH_GF1 (a : ℂ) : ScOperator LB1 LB1 :=
  (inlSc Bk ((GS1).prod GS1)).comp (fstSc Bk ((GS1).prod GS1)) +
    (inrSc Bk ((GS1).prod GS1)).comp ((saQJVH_PF1 δ h0 hmono a).comp (sndSc Bk ((GS1).prod GS1)))

theorem saQJVH_isScFam_GF (n : ℕ) :
    IsScFam n ℂ LB LB (ballπ (ContinuousLinearMap.id ℝ ℂ)) (saQJVH_GF δ h0 hmono A) :=
  (isScFam_const n _ _).add
    ((((saQJVH_isScFam_fX δ h0 hmono isCutoff_stdCutoff n).sandwich _ _).add
      ((saQJVH_isScFam_fY δ h0 hmono isCutoff_stdCutoff n).sandwich _ _)).sandwich _ _)

theorem saQJVH_isScFam_GF1 (n : ℕ) :
    IsScFam n ℂ LB1 LB1 (ballπ (ContinuousLinearMap.id ℝ ℂ)) (saQJVH_GF1 δ h0 hmono A) :=
  (isScFam_const n _ _).add
    ((((saQJVH_isScFam_fX1 δ h0 hmono isCutoff_stdCutoff n).sandwich _ _).add
      ((saQJVH_isScFam_fY1 δ h0 hmono isCutoff_stdCutoff n).sandwich _ _)).sandwich _ _)

variable {δ h0 hmono A}

lemma saQJVH_GF_apply (a : ℂ) (m : ℕ) (x : (LB) m) :
    saQJVH_GF δ h0 hmono A a m x =
      ((x.1, (saQJVH_fX δ h0 hmono isCutoff_stdCutoff a m x.2,
        saQJVH_fY δ h0 hmono isCutoff_stdCutoff a m x.2)) : (LB) m) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change x.1 + 0 = x.1; rw [add_zero]
  · change (0 : (GS) m) + (saQJVH_fX δ h0 hmono isCutoff_stdCutoff a m x.2 + 0) = _
    rw [zero_add, add_zero]
  · change (0 : (GS) m) + (0 + saQJVH_fY δ h0 hmono isCutoff_stdCutoff a m x.2) = _
    rw [zero_add, zero_add]

lemma saQJVH_GF1_apply (a : ℂ) (m : ℕ) (x : (LB1) m) :
    saQJVH_GF1 δ h0 hmono A a m x =
      ((x.1, (saQJVH_fX1 δ h0 hmono isCutoff_stdCutoff a m x.2,
        saQJVH_fY1 δ h0 hmono isCutoff_stdCutoff a m x.2)) : (LB1) m) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change x.1 + 0 = x.1; rw [add_zero]
  · change (0 : (GS1) m) + (saQJVH_fX1 δ h0 hmono isCutoff_stdCutoff a m x.2 + 0) = _
    rw [zero_add, add_zero]
  · change (0 : (GS1) m) + (0 + saQJVH_fY1 δ h0 hmono isCutoff_stdCutoff a m x.2) = _
    rw [zero_add, zero_add]

end G

/-! ## 3. Composition with `(a, x) ↦ (a, T(a) x)` on the disk -/

section Comp

variable {X Y Z : ScBanach}

/-- A map sc-smooth on the disk stays sc-smooth after `(a, x) ↦ (a, T(a) x)`, with the level
maps composed. -/
theorem saQJVH_comp_disk {T : ℂ → ScOperator X Y}
    (hT : ∀ n, IsScFam n ℂ X Y (ballπ (ContinuousLinearMap.id ℝ ℂ)) T)
    {g : ((ScBanach.const ℂ).prod Y) 0 → Z 0}
    (hg : IsScSmooth {y : ((ScBanach.const ℂ).prod Y) 0 | ‖y.1‖ < 1 / 2} g) :
    IsScSmooth {x : ((ScBanach.const ℂ).prod X) 0 | ‖x.1‖ < 1 / 2} (g ∘ saQJVH_parFam T) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod X) m), ‖x.1‖ < 1 / 2 →
      levelMap (g ∘ saQJVH_parFam T) m x =
        levelMap g m ((x.1, T x.1 m x.2) : ((ScBanach.const ℂ).prod Y) m) := by
  obtain ⟨hf, hfl⟩ := saQJVH_parFam_disk hT
  have hmaps : MapsTo (saQJVH_parFam T) {x : ((ScBanach.const ℂ).prod X) 0 | ‖x.1‖ < 1 / 2}
      {y : ((ScBanach.const ℂ).prod Y) 0 | ‖y.1‖ < 1 / 2} := fun _ hx => hx
  refine ⟨IsScSmooth.comp (saQJVC_isScDomain_disk X) (saQJVC_isScDomain_disk Y) hg hf hmaps,
    fun m x hx => ?_⟩
  rw [(hg 0).isSc0.levelMap_comp (hf 0).isSc0 hmaps (saQJVD_mem_lvlSet_disk hx), hfl m x hx]

end Comp

/-! ## 4. `Â` for one row and for all rows, `i = 0, 1` -/

section Ahat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

local notation "Bk" => blocks A δ h0 hmono
local notation "GS" => saQJVB_GS δ h0 hmono E
local notation "GS1" => saQJVF_GS1 δ h0 hmono E
local notation "LB" => saQJVF_LB δ h0 hmono A
local notation "LB1" => saQJVF_LB1 δ h0 hmono A
local notation "Z2" => Zs δ h0 hmono 2
local notation "fXs" => saQJVH_fX δ h0 hmono isCutoff_stdCutoff
local notation "fYs" => saQJVH_fY δ h0 hmono isCutoff_stdCutoff
local notation "fX1s" => saQJVH_fX1 δ h0 hmono isCutoff_stdCutoff
local notation "fY1s" => saQJVH_fY1 δ h0 hmono isCutoff_stdCutoff

/-- **`Â`, row `k`, `i = 0`**: `(a, u, η) ↦ (L^x_a(u) f(a, η), L^y_a(u) f^y(a, η))`. -/
def saQJVH_Ahat : ((ScBanach.const ℂ).prod LB) 0 → ((Z2).prod Z2) 0 :=
  saQJVF_pairL J q δ h0 hmono k A ∘ saQJVH_parFam (saQJVH_GF δ h0 hmono A)

/-- **`Â`, row `k`, `i = 1`**, `η ∈ F¹ ⊕ F¹`. -/
def saQJVH_Ahat1 : ((ScBanach.const ℂ).prod LB1) 0 → ((Z2).shift.prod (Z2).shift) 0 :=
  saQJVF_pairL1 J q δ h0 hmono k A ∘ saQJVH_parFam (saQJVH_GF1 δ h0 hmono A)

/-- **`Â` with all rows, `i = 0`**, values in `(F ⊕ F)ⁿ`. -/
def saQJVH_rowsAhat : ((ScBanach.const ℂ).prod LB) 0 → (saQJVG_RS δ h0 hmono E) 0 :=
  saQJVG_rowsL J q δ h0 hmono A ∘ saQJVH_parFam (saQJVH_GF δ h0 hmono A)

/-- **`Â` with all rows, `i = 1`**, values in `(F¹ ⊕ F¹)ⁿ`. -/
def saQJVH_rowsAhat1 : ((ScBanach.const ℂ).prod LB1) 0 → (saQJVG_RS1 δ h0 hmono E) 0 :=
  saQJVG_rowsL1 J q δ h0 hmono A ∘ saQJVH_parFam (saQJVH_GF1 δ h0 hmono A)

/-- **`Â` on the disk, row `k`, `i = 0`**: sc-smooth on `{|a| < 1/2} ⊕ (blocks ⊕ (F ⊕ F))`;
inside the disk its level-`m` map is `(L^x_a(u) f(a, η), L^y_a(u) f^y(a, η))`, and at `a = 0`
it is the memoir's `Â(0, u, η) = (A(u⁺) η⁺, A(u⁻) η⁻)`, built from the neck blocks. -/
theorem saQJVH_Ahat_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod LB) 0 | ‖x.1‖ < 1 / 2}
      (saQJVH_Ahat J q δ h0 hmono k A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod LB) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVH_Ahat J q δ h0 hmono k A) m x =
        ((saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1 (fXs x.1 m x.2.2),
          saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1 (fYs x.1 m x.2.2)) : ((Z2).prod Z2) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod LB) m), x.1 = 0 →
      levelMap (saQJVH_Ahat J q δ h0 hmono k A) m x =
        ((saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l))
            x.2.1 x.2.2.1,
          saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
            x.2.1 x.2.2.2) : ((Z2).prod Z2) m) := by
  obtain ⟨hs, hl, hl0⟩ := saQJVF_pairL_disk J q δ h0 hmono k A
  obtain ⟨hc, hcl⟩ := saQJVH_comp_disk (saQJVH_isScFam_GF δ h0 hmono A) hs
  refine ⟨hc, fun m x hx => ?_, fun m x hx => ?_⟩
  · rw [saQJVH_Ahat, hcl m x hx, saQJVH_GF_apply]
    exact hl m (_, (_, (_, _))) hx
  · have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
    rw [saQJVH_Ahat, hcl m x hx', saQJVH_GF_apply]
    have e := hl0 m ((x.1, (x.2.1, (fXs x.1 m x.2.2, fYs x.1 m x.2.2))) :
      ((ScBanach.const ℂ).prod LB) m) hx
    rw [e]
    simp only [hx]
    rw [saQJVH_fX_zero, saQJVH_fY_zero]

/-- **`Â` on the disk, row `k`, `i = 1`**: the same on `{|a| < 1/2} ⊕ (blocks ⊕ (F¹ ⊕ F¹))`. -/
theorem saQJVH_Ahat1_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod LB1) 0 | ‖x.1‖ < 1 / 2}
      (saQJVH_Ahat1 J q δ h0 hmono k A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod LB1) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVH_Ahat1 J q δ h0 hmono k A) m x =
        ((saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1 (fX1s x.1 m x.2.2),
          saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1 (fY1s x.1 m x.2.2)) : ((Z2).shift.prod (Z2).shift) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod LB1) m), x.1 = 0 →
      levelMap (saQJVH_Ahat1 J q δ h0 hmono k A) m x =
        ((saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l))
            x.2.1 x.2.2.1,
          saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
            x.2.1 x.2.2.2) : ((Z2).shift.prod (Z2).shift) m) := by
  obtain ⟨hs, hl, hl0⟩ := saQJVF_pairL1_disk J q δ h0 hmono k A
  obtain ⟨hc, hcl⟩ := saQJVH_comp_disk (saQJVH_isScFam_GF1 δ h0 hmono A) hs
  refine ⟨hc, fun m x hx => ?_, fun m x hx => ?_⟩
  · rw [saQJVH_Ahat1, hcl m x hx, saQJVH_GF1_apply]
    exact hl m (_, (_, (_, _))) hx
  · have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
    rw [saQJVH_Ahat1, hcl m x hx', saQJVH_GF1_apply]
    have e := hl0 m ((x.1, (x.2.1, (fX1s x.1 m x.2.2, fY1s x.1 m x.2.2))) :
      ((ScBanach.const ℂ).prod LB1) m) hx
    rw [e]
    simp only [hx]
    rw [saQJVH_fX1_zero, saQJVH_fY1_zero]

/-- The level maps of `Â` with all rows are those of the rows map at `(a, u, (f, f^y))`. -/
theorem saQJVH_levelMap_rowsAhat (m : ℕ) (a : ℂ) (ha : ‖a‖ < 1 / 2) (u : (Bk) m)
    (η : ((GS).prod GS) m) :
    levelMap (saQJVH_rowsAhat J q δ h0 hmono A) m ((a, (u, η)) : ((ScBanach.const ℂ).prod LB) m) =
      levelMap (saQJVG_rowsL J q δ h0 hmono A) m
        ((a, (u, (fXs a m η, fYs a m η))) : ((ScBanach.const ℂ).prod LB) m) := by
  obtain ⟨hc, hcl⟩ := saQJVH_comp_disk (saQJVH_isScFam_GF δ h0 hmono A)
    (saQJVG_rowsL_disk J q δ h0 hmono A).1
  rw [saQJVH_rowsAhat, hcl m _ ha, saQJVH_GF_apply]

theorem saQJVH_levelMap_rowsAhat1 (m : ℕ) (a : ℂ) (ha : ‖a‖ < 1 / 2) (u : (Bk) m)
    (η : ((GS1).prod GS1) m) :
    levelMap (saQJVH_rowsAhat1 J q δ h0 hmono A) m
        ((a, (u, η)) : ((ScBanach.const ℂ).prod LB1) m) =
      levelMap (saQJVG_rowsL1 J q δ h0 hmono A) m
        ((a, (u, (fX1s a m η, fY1s a m η))) : ((ScBanach.const ℂ).prod LB1) m) := by
  obtain ⟨hc, hcl⟩ := saQJVH_comp_disk (saQJVH_isScFam_GF1 δ h0 hmono A)
    (saQJVG_rowsL1_disk J q δ h0 hmono A).1
  rw [saQJVH_rowsAhat1, hcl m _ ha, saQJVH_GF1_apply]

/-- **`Â` with all rows on the disk, `i = 0`**: sc-smooth, with the level maps of the rows
inside the disk, and the memoir's `Â(0, u, η) = (A(u⁺) η⁺, A(u⁻) η⁻)` at `a = 0`. -/
theorem saQJVH_rowsAhat_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod LB) 0 | ‖x.1‖ < 1 / 2}
      (saQJVH_rowsAhat J q δ h0 hmono A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod LB) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVH_rowsAhat J q δ h0 hmono A) m x =
        ((fun k => ((saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1 (fXs x.1 m x.2.2),
          saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1 (fYs x.1 m x.2.2)) : ((Z2).prod Z2) m)) : (saQJVG_RS δ h0 hmono E) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod LB) m), x.1 = 0 →
      levelMap (saQJVH_rowsAhat J q δ h0 hmono A) m x =
        ((fun k => ((saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l))
            x.2.1 x.2.2.1,
          saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
            x.2.1 x.2.2.2) : ((Z2).prod Z2) m)) : (saQJVG_RS δ h0 hmono E) m) := by
  obtain ⟨hs, hl, hl0⟩ := saQJVG_rowsL_disk J q δ h0 hmono A
  obtain ⟨hc, hcl⟩ := saQJVH_comp_disk (saQJVH_isScFam_GF δ h0 hmono A) hs
  refine ⟨hc, fun m x hx => ?_, fun m x hx => ?_⟩
  · rw [saQJVH_rowsAhat, hcl m x hx, saQJVH_GF_apply]
    exact hl m (_, (_, (_, _))) hx
  · have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
    rw [saQJVH_rowsAhat, hcl m x hx', saQJVH_GF_apply]
    have e := hl0 m ((x.1, (x.2.1, (fXs x.1 m x.2.2, fYs x.1 m x.2.2))) :
      ((ScBanach.const ℂ).prod LB) m) hx
    rw [e]
    simp only [hx]
    rw [saQJVH_fX_zero, saQJVH_fY_zero]

/-- **`Â` with all rows on the disk, `i = 1`**. -/
theorem saQJVH_rowsAhat1_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod LB1) 0 | ‖x.1‖ < 1 / 2}
      (saQJVH_rowsAhat1 J q δ h0 hmono A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod LB1) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVH_rowsAhat1 J q δ h0 hmono A) m x =
        ((fun k => ((saQJVE_L1 J q δ h0 hmono m k
            (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2.1 (fX1s x.1 m x.2.2),
          saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1 (fY1s x.1 m x.2.2)) : ((Z2).shift.prod (Z2).shift) m)) :
          (saQJVG_RS1 δ h0 hmono E) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod LB1) m), x.1 = 0 →
      levelMap (saQJVH_rowsAhat1 J q δ h0 hmono A) m x =
        ((fun k => ((saQJVE_L1 J q δ h0 hmono m k
            (fun l => neckWL δ h0 hmono m (glNodeX A, l)) x.2.1 x.2.2.1,
          saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
            x.2.1 x.2.2.2) : ((Z2).shift.prod (Z2).shift) m)) :
          (saQJVG_RS1 δ h0 hmono E) m) := by
  obtain ⟨hs, hl, hl0⟩ := saQJVG_rowsL1_disk J q δ h0 hmono A
  obtain ⟨hc, hcl⟩ := saQJVH_comp_disk (saQJVH_isScFam_GF1 δ h0 hmono A) hs
  refine ⟨hc, fun m x hx => ?_, fun m x hx => ?_⟩
  · rw [saQJVH_rowsAhat1, hcl m x hx, saQJVH_GF1_apply]
    exact hl m (_, (_, (_, _))) hx
  · have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
    rw [saQJVH_rowsAhat1, hcl m x hx', saQJVH_GF1_apply]
    have e := hl0 m ((x.1, (x.2.1, (fX1s x.1 m x.2.2, fY1s x.1 m x.2.2))) :
      ((ScBanach.const ℂ).prod LB1) m) hx
    rw [e]
    simp only [hx]
    rw [saQJVH_fX1_zero, saQJVH_fY1_zero]

/-- `((a, u), η) ↦ (a, u)`. -/
def saQJVH_selAU : ScOperator ((ScBanach.const ℂ).prod LB) ((ScBanach.const ℂ).prod Bk) where
  lvl _ := (ContinuousLinearMap.id ℝ ℂ).prodMap (ContinuousLinearMap.fst ℝ _ _)
  incl_comm _ _ := rfl

/-- **The bundle map of Prop 4.12 (1)**: `((a, u), η) ↦ ((a, u), Â(a, u, η))` is sc-smooth on
`{|a| < 1/2} ⊕ (blocks ⊕ (F ⊕ F))`, with all rows. -/
theorem saQJVH_bundle_isScSmooth :
    IsScSmooth {x : ((ScBanach.const ℂ).prod LB) 0 | ‖x.1‖ < 1 / 2}
      (scPair (saQJVH_selAU δ h0 hmono A 0) (saQJVH_rowsAhat J q δ h0 hmono A)) := by
  have hU := saQJVC_isScDomain_disk LB
  exact ((saQJVH_selAU δ h0 hmono A).isScSmooth hU).scPair hU
    (saQJVH_rowsAhat_disk J q δ h0 hmono A).1

end Ahat

/-! ## 5. Prop 4.12 (1) for `Â` -/

section One

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ)

/-- **Prop 4.12 (1) for `Â`, `i = 0, 1`**: given a level `m`, a bound `ρ₀` and `ε > 0`, there is
`ρ > 0` such that for every section atlas, every `a` with `|a| < 1/2` (`a = 0` included) and all
level-`m` blocks `u₀, u` with `‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < ρ`,
`‖Â(a, u, η) - Â(a, u₀, η)‖ ≤ ε ‖η‖` for all `η ∈ F_m ⊕ F_m`, resp. `η ∈ F¹_m ⊕ F¹_m`, with all
rows (max norm over rows and halves).  Here `Â` includes the hat gluing `f(a, η)`. -/
theorem saQJVH_prop412_one (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ), ‖a‖ < 1 / 2 →
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      (∀ η : ((saQJVB_GS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)) m,
        ‖levelMap (saQJVH_rowsAhat J q δ h0 hmono A) m
              ((a, (u, η)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m) -
            levelMap (saQJVH_rowsAhat J q δ h0 hmono A) m
              ((a, (u₀, η)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m)‖ ≤
          ε * ‖η‖) ∧
      (∀ η : ((saQJVF_GS1 δ h0 hmono E).prod (saQJVF_GS1 δ h0 hmono E)) m,
        ‖levelMap (saQJVH_rowsAhat1 J q δ h0 hmono A) m
              ((a, (u, η)) : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m) -
            levelMap (saQJVH_rowsAhat1 J q δ h0 hmono A) m
              ((a, (u₀, η)) : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m)‖ ≤
          ε * ‖η‖) := by
  obtain ⟨C, hC, hf⟩ := saQJVH_f_unif (E := E) (δ := δ) (h0 := h0) (hmono := hmono)
    (hβ := isCutoff_stdCutoff) m
  obtain ⟨C₁, hC₁, hf₁⟩ := saQJVH_f1_unif (E := E) (δ := δ) (h0 := h0) (hmono := hmono)
    (hβ := isCutoff_stdCutoff) m
  set K := max C C₁ + 1
  have hK : 0 < K := by positivity
  obtain ⟨ρ, hρ, h⟩ := saQJVG_prop412_one_rows J q δ h0 hmono m ρ₀ (ε / K) (div_pos hε hK)
  refine ⟨ρ, hρ, fun A a ha u₀ u hu₀ hu => ⟨fun η => ?_, fun η => ?_⟩⟩
  · rw [saQJVH_levelMap_rowsAhat J q δ h0 hmono A m a ha,
      saQJVH_levelMap_rowsAhat J q δ h0 hmono A m a ha]
    set g : ((saQJVB_GS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)) m :=
      (saQJVH_fX δ h0 hmono isCutoff_stdCutoff a m η, saQJVH_fY δ h0 hmono isCutoff_stdCutoff a m η)
    have hg : ‖g‖ ≤ K * ‖η‖ := by
      refine norm_prod_le_iff.2 ⟨(hf a η).1.trans ?_, (hf a η).2.trans ?_⟩ <;>
        exact mul_le_mul_of_nonneg_right (by simp only [K]; linarith [le_max_left C C₁])
          (norm_nonneg _)
    calc _ ≤ ε / K * ‖g‖ := (h A a ha u₀ u hu₀ hu).1 g
      _ ≤ ε / K * (K * ‖η‖) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = ε * ‖η‖ := by field_simp
  · rw [saQJVH_levelMap_rowsAhat1 J q δ h0 hmono A m a ha,
      saQJVH_levelMap_rowsAhat1 J q δ h0 hmono A m a ha]
    set g : ((saQJVF_GS1 δ h0 hmono E).prod (saQJVF_GS1 δ h0 hmono E)) m :=
      (saQJVH_fX1 δ h0 hmono isCutoff_stdCutoff a m η,
        saQJVH_fY1 δ h0 hmono isCutoff_stdCutoff a m η)
    have hg : ‖g‖ ≤ K * ‖η‖ := by
      refine norm_prod_le_iff.2 ⟨(hf₁ a η).1.trans ?_, (hf₁ a η).2.trans ?_⟩ <;>
        exact mul_le_mul_of_nonneg_right (by simp only [K]; linarith [le_max_right C C₁])
          (norm_nonneg _)
    calc _ ≤ ε / K * ‖g‖ := (h A a ha u₀ u hu₀ hu).2 g
      _ ≤ ε / K * (K * ‖η‖) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = ε * ‖η‖ := by field_simp

end One

end GWMemoir
