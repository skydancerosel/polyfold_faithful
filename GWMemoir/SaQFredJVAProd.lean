import GWMemoir.SaQFredJVAMult
import Polyfold.Chapter2.StrongBundleSectionOps

/-!
# Prop 4.12 (2) jointly in `a`: products of multipliers with sc-smooth maps, and the cut-off
gluing on the scale

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2) (p. 107)
and its proof (pp. 165–169).

* **`saQJVA_mulComp_isScSmooth`** (the product lemma): for a smooth `c : P → ℝ` on a
  finite-dimensional `P` and an sc-smooth `f : P ⊕ X → H^{ℓ+m,δ_m}(ℝ × S¹)`, the map
  `(p, x) ↦ χ(s - c(p)) · f(p, x)` is sc-smooth.  It is the chain rule applied to
  `(c, u) ↦ χ(s - c) u` (`saQJVA_mul_isScSmooth`) and the pair `(c ∘ pr₁, f)`.
* `saQJVA_reflY_isScSmooth`: `(p, (x, y)) ↦ u_y(R - s, ϑ - t)` on `ℝ² ⊕ (E ⊕ E)`, from
  `saQJVA_refl_isScSmooth`.
* **`saQJVA_glue_isScSmooth`**: the cut-off gluing of two cylinder functions
  `(R, ϑ, x, y) ↦ β_{R+4} (β_R x + (1 - β_R) y(R - s, ϑ - t))` (the form of `glCutG`,
  `GlueCut.lean`) is sc-smooth on `ℝ² ⊕ (E ⊕ E)`, `E_m = H^{ℓ+m,δ_m}(ℝ × S¹)`, for every cut-off
  `β`, jointly in `(R, ϑ)`.  `saQJVA_glue_apply` identifies it with the multiplier operators
  `mulHL _ (Neck.m1 …)`, `mulHL _ (Neck.m2 …)` used by `glCutG`.
* **`saQJVA_glueY_isScSmooth`**: the same for the gluing read in the `y` coordinates,
  `(R, ϑ, x, y) ↦ [(1 - β_{R-4}) (β_R x + (1 - β_R) y(R - s, ϑ - t))](R - s, ϑ - t)` (the form of
  `glCutY`, `GlueCutY.lean`; `saQJVA_glueY_apply`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (Zs famMap famDom δ_nonneg mulHL reflH IsCutoff βa fstSc sndSc)

noncomputable section

namespace GWMemoir

/-! ## 1. The product lemma -/

section Prod

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {X : ScBanach} {χ : ℝ → ℝ} (hχ : saQJVA_CBdd χ) (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- A smooth function of the parameter is sc-smooth on `P ⊕ X`. -/
lemma saQJVA_param_isScSmooth {c : P → ℝ} (hc : ContDiff ℝ ∞ c) :
    IsScSmooth (E := (ScBanach.const P).prod X) (F := ScBanach.const ℝ) univ
      (fun x => c x.1) :=
  IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _)
    (hc.comp contDiff_fst).contDiffOn

/-- **The product lemma**: `(p, x) ↦ χ(s - c(p)) · f(p, x)` is sc-smooth when `c` is `C^∞` and
`f` is sc-smooth. -/
theorem saQJVA_mulComp_isScSmooth {c : P → ℝ} (hc : ContDiff ℝ ∞ c)
    {f : ((ScBanach.const P).prod X) 0 → (Zs δ h0 hmono ℓ) 0}
    (hf : IsScSmooth (univ : Set (((ScBanach.const P).prod X) 0)) f) :
    IsScSmooth (univ : Set (((ScBanach.const P).prod X) 0))
      (fun x => saQJVA_mulSc hχ ℓ δ h0 hmono (c x.1) 0 (f x)) :=
  IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _)
    (saQJVA_mul_isScSmooth hχ ℓ δ h0 hmono)
    ((saQJVA_param_isScSmooth hc).scPair (isScDomain_univ _) hf) (mapsTo_univ _ _)

end Prod

/-! ## 2. The reflected second block -/

section Glue

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The domain scale `ℝ² ⊕ (E ⊕ E)`, `E_m = H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
abbrev saQJVA_DomSc : ScBanach :=
  (ScBanach.const (ℝ × ℝ)).prod ((Zs δ h0 hmono ℓ).prod (Zs δ h0 hmono ℓ))

local notation "Dom" => (saQJVA_DomSc ℓ δ h0 hmono) 0

/-- `(p, (x, y)) ↦ (p, y)` as an sc-operator. -/
def saQJVA_pickY : ScOperator (saQJVA_DomSc ℓ δ h0 hmono)
    ((ScBanach.const (ℝ × ℝ)).prod (Zs δ h0 hmono ℓ)) where
  lvl _ := (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  incl_comm _ _ := rfl

/-- `(p, (x, y)) ↦ x` as an sc-operator. -/
def saQJVA_pickX : ScOperator (saQJVA_DomSc ℓ δ h0 hmono) (Zs δ h0 hmono ℓ) :=
  (fstSc (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ)).comp (sndSc _ _)

/-- `(p, (x, y)) ↦ y(R - s, ϑ - t)` is sc-smooth. -/
theorem saQJVA_reflY_isScSmooth :
    IsScSmooth (E := saQJVA_DomSc ℓ δ h0 hmono) (F := Zs δ h0 hmono ℓ) univ
      (fun x => reflH x.1.1 x.1.2 x.2.2) := by
  have h := IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _)
    (saQJVA_refl_isScSmooth ℓ δ h0 hmono)
    ((saQJVA_pickY ℓ δ h0 hmono).isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)
  exact IsScSmooth.congr (isScDomain_univ _) (fun _ _ => rfl) h

/-- `(p, (x, y)) ↦ x` is sc-smooth. -/
theorem saQJVA_pickX_isScSmooth :
    IsScSmooth (E := saQJVA_DomSc ℓ δ h0 hmono) (F := Zs δ h0 hmono ℓ) univ
      (fun x => x.2.1) :=
  (saQJVA_pickX ℓ δ h0 hmono).isScSmooth (isScDomain_univ _)

/-! ## 3. The cut-off gluing on the scale -/

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- `β` is in the class `saQJVA_CBdd`. -/
lemma saQJVA_cbdd_β : saQJVA_CBdd fun s => β s := saQJVA_cbdd_Fβ hβ (F := id) contDiff_id

include hβ in
/-- `1 - β` is in the class `saQJVA_CBdd`. -/
lemma saQJVA_cbdd_1β : saQJVA_CBdd fun s => 1 - β s :=
  saQJVA_cbdd_Fβ hβ (F := fun b => 1 - b) (contDiff_const.sub contDiff_id)

/-- **The cut-off gluing on the scale**:
`G(R, ϑ, x, y) = β_{R+4} · (β_R · x + (1 - β_R) · y(R - s, ϑ - t))`, `β_R = β(· - R/2)`. -/
def saQJVA_glue (x : Dom) : (Zs δ h0 hmono ℓ) 0 :=
  saQJVA_mulSc (saQJVA_cbdd_β hβ) ℓ δ h0 hmono ((x.1.1 + 4) / 2) 0
    (saQJVA_mulSc (saQJVA_cbdd_β hβ) ℓ δ h0 hmono (x.1.1 / 2) 0 x.2.1 +
      saQJVA_mulSc (saQJVA_cbdd_1β hβ) ℓ δ h0 hmono (x.1.1 / 2) 0 (reflH x.1.1 x.1.2 x.2.2))

/-- The gluing is built from the multipliers `β_{R+4}`, `β_R`, `1 - β_R` of `glCutG`. -/
theorem saQJVA_glue_apply (x : Dom) :
    saQJVA_glue ℓ δ h0 hmono hβ x =
      mulHL _ (Neck.m1 hβ (x.1.1 + 4) (ℓ + 0))
        (mulHL _ (Neck.m1 hβ x.1.1 (ℓ + 0)) x.2.1 +
          mulHL _ (Neck.m2 hβ x.1.1 (ℓ + 0)) (reflH x.1.1 x.1.2 x.2.2)) := rfl

/-- **The cut-off gluing is sc-smooth jointly in `(R, ϑ)`** on `ℝ² ⊕ (E ⊕ E)`,
`E_m = H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
theorem saQJVA_glue_isScSmooth :
    IsScSmooth (univ : Set Dom) (saQJVA_glue ℓ δ h0 hmono hβ) := by
  have hR : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 / 2 := contDiff_fst.div_const 2
  have hR4 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 + 4) / 2 :=
    (contDiff_fst.add contDiff_const).div_const 2
  have h1 := saQJVA_mulComp_isScSmooth (saQJVA_cbdd_β hβ) ℓ δ h0 hmono hR
    (saQJVA_pickX_isScSmooth ℓ δ h0 hmono)
  have h2 := saQJVA_mulComp_isScSmooth (saQJVA_cbdd_1β hβ) ℓ δ h0 hmono hR
    (saQJVA_reflY_isScSmooth ℓ δ h0 hmono)
  exact saQJVA_mulComp_isScSmooth (saQJVA_cbdd_β hβ) ℓ δ h0 hmono hR4
    (IsScSmooth.add (isScDomain_univ _) h1 h2)

/-- The glued pair before the outer cut-off: `β_R · x + (1 - β_R) · y(R - s, ϑ - t)`. -/
def saQJVA_glueW (x : Dom) : (Zs δ h0 hmono ℓ) 0 :=
  saQJVA_mulSc (saQJVA_cbdd_β hβ) ℓ δ h0 hmono (x.1.1 / 2) 0 x.2.1 +
    saQJVA_mulSc (saQJVA_cbdd_1β hβ) ℓ δ h0 hmono (x.1.1 / 2) 0 (reflH x.1.1 x.1.2 x.2.2)

lemma saQJVA_glueW_isScSmooth :
    IsScSmooth (univ : Set Dom) (saQJVA_glueW ℓ δ h0 hmono hβ) := by
  have hR : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 / 2 := contDiff_fst.div_const 2
  exact IsScSmooth.add (isScDomain_univ _)
    (saQJVA_mulComp_isScSmooth (saQJVA_cbdd_β hβ) ℓ δ h0 hmono hR
      (saQJVA_pickX_isScSmooth ℓ δ h0 hmono))
    (saQJVA_mulComp_isScSmooth (saQJVA_cbdd_1β hβ) ℓ δ h0 hmono hR
      (saQJVA_reflY_isScSmooth ℓ δ h0 hmono))

/-- **The cut-off gluing read in the `y` coordinates** (the form of `glCutY`, `GlueCutY.lean`):
`G_y(R, ϑ, x, y) = (1 - β_{R-4}) · (β_R · x + (1 - β_R) · y(R - s, ϑ - t))`, read at
`(R - s, ϑ - t)`. -/
def saQJVA_glueY (x : Dom) : (Zs δ h0 hmono ℓ) 0 :=
  reflH x.1.1 x.1.2 (saQJVA_mulSc (saQJVA_cbdd_1β hβ) ℓ δ h0 hmono ((x.1.1 - 4) / 2) 0
    (saQJVA_glueW ℓ δ h0 hmono hβ x))

/-- The `y` gluing is built from the multipliers `1 - β_{R-4}`, `β_R`, `1 - β_R` of `glCutY`. -/
theorem saQJVA_glueY_apply (x : Dom) :
    saQJVA_glueY ℓ δ h0 hmono hβ x =
      reflH x.1.1 x.1.2 (mulHL _ (Neck.m2 hβ (x.1.1 - 4) (ℓ + 0))
        (mulHL _ (Neck.m1 hβ x.1.1 (ℓ + 0)) x.2.1 +
          mulHL _ (Neck.m2 hβ x.1.1 (ℓ + 0)) (reflH x.1.1 x.1.2 x.2.2))) := rfl

/-- **The `y` cut-off gluing is sc-smooth jointly in `(R, ϑ)`** on `ℝ² ⊕ (E ⊕ E)`. -/
theorem saQJVA_glueY_isScSmooth :
    IsScSmooth (univ : Set Dom) (saQJVA_glueY ℓ δ h0 hmono hβ) := by
  have hR4 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 - 4) / 2 :=
    (contDiff_fst.sub contDiff_const).div_const 2
  have hg := saQJVA_mulComp_isScSmooth (saQJVA_cbdd_1β hβ) ℓ δ h0 hmono hR4
    (saQJVA_glueW_isScSmooth ℓ δ h0 hmono hβ)
  have hp : IsScSmooth (E := saQJVA_DomSc ℓ δ h0 hmono) (F := ScBanach.const (ℝ × ℝ)) univ
      (fun x => x.1) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiff_fst.contDiffOn
  have h := IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _)
    (saQJVA_refl_isScSmooth ℓ δ h0 hmono) (hp.scPair (isScDomain_univ _) hg) (mapsTo_univ _ _)
  exact IsScSmooth.congr (isScDomain_univ _) (fun _ _ => rfl) h

/-- A cut-off exists, so the statement applies (`isCutoff_stdCutoff`). -/
theorem saQJVA_glue_isScSmooth_std :
    IsScSmooth (univ : Set Dom) (saQJVA_glue ℓ δ h0 hmono Neck.isCutoff_stdCutoff) ∧
      IsScSmooth (univ : Set Dom) (saQJVA_glueY ℓ δ h0 hmono Neck.isCutoff_stdCutoff) :=
  ⟨saQJVA_glue_isScSmooth ℓ δ h0 hmono Neck.isCutoff_stdCutoff,
    saQJVA_glueY_isScSmooth ℓ δ h0 hmono Neck.isCutoff_stdCutoff⟩

end Glue

end GWMemoir
