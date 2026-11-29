import GWMemoir.SobolevCompC1
import GWMemoir.Scales

/-!
# Composition with a smooth function is sc¹ on the scale `H^{ℓ+m,δ_m}(ℝ × S¹)`, `ℓ ≥ 3`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the scales) and §4.3
(the sc-smoothness of the Cauchy–Riemann section, built from compositions with smooth functions).
On the sc-Banach space `E = scCylOff ℓ δ` (`E_m = H^{ℓ+m,δ_m}(ℝ × S¹)`, `δ` strictly increasing,
`δ₀ ≥ 0`), for `ℓ ≥ 3` and `G` smooth with `G 0 = 0`:

* `toBase_compLvl`, `toBase_dCompLvl`: the level maps `u ↦ G ∘ u` and `(u, h) ↦ G'(u) h` of
  `GWMemoir.SobolevCompC1` commute with the inclusions `E_m → E_0`.
* **`isSc1With_compH`**: `f = G ∘ · : E → E` is sc¹ (Definition 1.1.15 of the book) with the
  derivative family `Df(x) h = G'(x) h`: it is sc⁰, `f : E₁ → E₀` has derivative `Df(x) ∘ ι₁`
  at every `x ∈ E₁`, and the tangent map `Tf(x, h) = (G ∘ x, G'(x) h)` is sc⁰ on
  `TE = E¹ ⊕ E`.  `isSc1_compH` is the existential form.
* `levelMap_compH`: on level `m` the induced map is `G ∘ ·` of `H^{ℓ+m,δ_m}`, which is `C^∞`
  (`contDiff_levelMap_compH`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.SobAlg.CompC1

section Sc

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 3 ≤ ℓ)
  {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0)

/-- The scale `E_m = H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
abbrev Esc : ScBanach := GWMemoir.Neck.scCylOff ℓ δ h0 hmono

include hℓ in
lemma three_le_lvl (m : ℕ) : 3 ≤ ℓ + m := by omega

/-- `G ∘ ·` on level `m`. -/
def compLvl (m : ℕ) (u : Esc ℓ δ h0 hmono m) : Esc ℓ δ h0 hmono m :=
  compH (three_le_lvl ℓ hℓ m) (GWMemoir.Neck.δ_nonneg δ h0 hmono m) hG hG0 u

/-- `(u, h) ↦ G'(u) h` on level `m`. -/
def dCompLvl (m : ℕ) (u : Esc ℓ δ h0 hmono m) : Esc ℓ δ h0 hmono m →L[ℝ] Esc ℓ δ h0 hmono m :=
  dComp (three_le_lvl ℓ hℓ m) (GWMemoir.Neck.δ_nonneg δ h0 hmono m) hG u

lemma val_toBase_Esc (m : ℕ) (u : Esc ℓ δ h0 hmono m) :
    H.val ((Esc ℓ δ h0 hmono).toBase m u) = H.val u :=
  GWMemoir.Neck.val_toBaseOff ℓ δ h0 hmono m u

/-- The level maps of `G ∘ ·` commute with the inclusions. -/
theorem toBase_compLvl (m : ℕ) (u : Esc ℓ δ h0 hmono m) :
    (Esc ℓ δ h0 hmono).toBase m (compLvl ℓ δ h0 hmono hℓ hG hG0 m u) =
      compLvl ℓ δ h0 hmono hℓ hG hG0 0 ((Esc ℓ δ h0 hmono).toBase m u) := by
  refine eq_compH (three_le_lvl ℓ hℓ 0) (GWMemoir.Neck.δ_nonneg δ h0 hmono 0) hG hG0 ?_
  rw [val_toBase_Esc, val_toBase_Esc]
  exact val_compH (three_le_lvl ℓ hℓ m) (GWMemoir.Neck.δ_nonneg δ h0 hmono m) hG hG0 u

/-- The level derivatives commute with the inclusions. -/
theorem toBase_dCompLvl (m : ℕ) (u h : Esc ℓ δ h0 hmono m) :
    (Esc ℓ δ h0 hmono).toBase m (dCompLvl ℓ δ h0 hmono hℓ hG m u h) =
      dCompLvl ℓ δ h0 hmono hℓ hG 0 ((Esc ℓ δ h0 hmono).toBase m u)
        ((Esc ℓ δ h0 hmono).toBase m h) := by
  apply valCLM_injective
  refine Lp.ext ?_
  change (H.val ((Esc ℓ δ h0 hmono).toBase m (dCompLvl ℓ δ h0 hmono hℓ hG m u h)) :
    ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (dCompLvl ℓ δ h0 hmono hℓ hG 0 ((Esc ℓ δ h0 hmono).toBase m u)
        ((Esc ℓ δ h0 hmono).toBase m h))
  rw [val_toBase_Esc]
  have h1 := val_dComp (three_le_lvl ℓ hℓ m) (GWMemoir.Neck.δ_nonneg δ h0 hmono m) hG u h
  have h2 := val_dComp (three_le_lvl ℓ hℓ 0) (GWMemoir.Neck.δ_nonneg δ h0 hmono 0) hG
    ((Esc ℓ δ h0 hmono).toBase m u) ((Esc ℓ δ h0 hmono).toBase m h)
  rw [val_toBase_Esc, val_toBase_Esc] at h2
  exact h1.trans h2.symm

/-- The composition map `f = G ∘ ·` on `E₀ = H^{ℓ,δ₀}`. -/
abbrev fSc : Esc ℓ δ h0 hmono 0 → Esc ℓ δ h0 hmono 0 := compLvl ℓ δ h0 hmono hℓ hG hG0 0

/-- The derivative family `Df(x) = G'(x) ·`, `x ∈ E₁`. -/
def DSc (x : Esc ℓ δ h0 hmono 1) : Esc ℓ δ h0 hmono 0 →L[ℝ] Esc ℓ δ h0 hmono 0 :=
  dCompLvl ℓ δ h0 hmono hℓ hG 0 ((Esc ℓ δ h0 hmono).toBase 1 x)

/-- On level `m`, the map induced by `f` is `G ∘ ·` of `H^{ℓ+m,δ_m}`. -/
theorem levelMap_compH (m : ℕ) (u : Esc ℓ δ h0 hmono m) :
    levelMap (fSc ℓ δ h0 hmono hℓ hG hG0) m u = compLvl ℓ δ h0 hmono hℓ hG hG0 m u :=
  levelMap_eq_of_toBase_eq (toBase_compLvl ℓ δ h0 hmono hℓ hG hG0 m u)

/-- The level map is `C^∞` on every level. -/
theorem contDiff_levelMap_compH (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (fSc ℓ δ h0 hmono hℓ hG hG0) m) := by
  rw [funext (levelMap_compH ℓ δ h0 hmono hℓ hG hG0 m)]
  exact contDiff_compH (three_le_lvl ℓ hℓ m) (GWMemoir.Neck.δ_nonneg δ h0 hmono m) hG hG0

theorem isSc0_compH : IsSc0 (Esc ℓ δ h0 hmono) (Esc ℓ δ h0 hmono) univ
    (fSc ℓ δ h0 hmono hℓ hG hG0) where
  mem_range m x _ := ⟨compLvl ℓ δ h0 hmono hℓ hG hG0 m x, toBase_compLvl ℓ δ h0 hmono hℓ hG hG0 m x⟩
  continuousOn m := by
    rw [funext (levelMap_compH ℓ δ h0 hmono hℓ hG hG0 m)]
    exact (continuous_compH (three_le_lvl ℓ hℓ m) (GWMemoir.Neck.δ_nonneg δ h0 hmono m) hG
      hG0).continuousOn

/-- The level-`m` tangent map: `(x, h) ↦ (G ∘ x, G'(x) h)` on `E_{m+1} × E_m`. -/
def tanLvl (m : ℕ) (p : (Esc ℓ δ h0 hmono).tangent m) : (Esc ℓ δ h0 hmono).tangent m :=
  (compLvl ℓ δ h0 hmono hℓ hG hG0 (m + 1) p.1,
    dCompLvl ℓ δ h0 hmono hℓ hG m ((Esc ℓ δ h0 hmono).incl m p.1) p.2)

lemma toBase_one_shift (m : ℕ) (y : Esc ℓ δ h0 hmono (m + 1)) :
    (Esc ℓ δ h0 hmono).toBase 1 ((Esc ℓ δ h0 hmono).shift.toBase m y) =
      (Esc ℓ δ h0 hmono).toBase (m + 1) y :=
  ((Esc ℓ δ h0 hmono).shift_toBase m y).symm

theorem toBase_tanLvl (m : ℕ) (p : (Esc ℓ δ h0 hmono).tangent m) :
    (Esc ℓ δ h0 hmono).tangent.toBase m (tanLvl ℓ δ h0 hmono hℓ hG hG0 m p) =
      tangentMapWith (fSc ℓ δ h0 hmono hℓ hG hG0) (DSc ℓ δ h0 hmono hℓ hG)
        ((Esc ℓ δ h0 hmono).tangent.toBase m p) := by
  rw [ScBanach.tangent_toBase, ScBanach.tangent_toBase]
  simp only [tangentMapWith, tanLvl]
  refine Prod.ext ?_ ?_
  · change (Esc ℓ δ h0 hmono).shift.toBase m (compLvl ℓ δ h0 hmono hℓ hG hG0 (m + 1) p.1) =
      levelMap (fSc ℓ δ h0 hmono hℓ hG hG0) 1 ((Esc ℓ δ h0 hmono).shift.toBase m p.1)
    rw [levelMap_compH]
    apply (Esc ℓ δ h0 hmono).toBase_injective 1
    rw [toBase_one_shift, toBase_compLvl, toBase_compLvl, toBase_one_shift]
  · change (Esc ℓ δ h0 hmono).toBase m (dCompLvl ℓ δ h0 hmono hℓ hG m ((Esc ℓ δ h0 hmono).incl m p.1) p.2) =
      DSc ℓ δ h0 hmono hℓ hG ((Esc ℓ δ h0 hmono).shift.toBase m p.1) ((Esc ℓ δ h0 hmono).toBase m p.2)
    rw [toBase_dCompLvl, DSc, toBase_one_shift, ScScale.toBase_succ]

/-- **`u ↦ G ∘ u` is sc¹** on `H^{ℓ+m,δ_m}(ℝ × S¹)`, `ℓ ≥ 3` (Definition 1.1.15 of the book),
with the derivative family `Df(x) h = G'(x) h`. -/
theorem isSc1With_compH : IsSc1With (E := Esc ℓ δ h0 hmono) (F := Esc ℓ δ h0 hmono) univ
    (fSc ℓ δ h0 hmono hℓ hG hG0) (DSc ℓ δ h0 hmono hℓ hG) where
  isSc0 := isSc0_compH ℓ δ h0 hmono hℓ hG hG0
  hasFDerivWithinAt x _ :=
    ((hasFDerivAt_compH (three_le_lvl ℓ hℓ 0) (GWMemoir.Neck.δ_nonneg δ h0 hmono 0) hG hG0
      _).comp x ((Esc ℓ δ h0 hmono).toBase 1).hasFDerivAt).hasFDerivWithinAt
  tangent_isSc0 :=
    { mem_range := fun m p _ => ⟨tanLvl ℓ δ h0 hmono hℓ hG hG0 m p,
        toBase_tanLvl ℓ δ h0 hmono hℓ hG hG0 m p⟩
      continuousOn := fun m => by
        have e : levelMap (tangentMapWith (fSc ℓ δ h0 hmono hℓ hG hG0) (DSc ℓ δ h0 hmono hℓ hG)) m =
            tanLvl ℓ δ h0 hmono hℓ hG hG0 m :=
          funext fun p => levelMap_eq_of_toBase_eq (toBase_tanLvl ℓ δ h0 hmono hℓ hG hG0 m p)
        rw [e]
        refine Continuous.continuousOn ?_
        refine ((continuous_compH (three_le_lvl ℓ hℓ (m + 1))
          (GWMemoir.Neck.δ_nonneg δ h0 hmono (m + 1)) hG hG0).comp continuous_fst).prodMk ?_
        exact ((continuous_dComp (three_le_lvl ℓ hℓ m) (GWMemoir.Neck.δ_nonneg δ h0 hmono m)
          hG).comp
          (((Esc ℓ δ h0 hmono).incl m).continuous.comp continuous_fst)).clm_apply continuous_snd }

theorem isSc1_compH : IsSc1 (E := Esc ℓ δ h0 hmono) (F := Esc ℓ δ h0 hmono) univ
    (fSc ℓ δ h0 hmono hℓ hG hG0) :=
  (isSc1With_compH ℓ δ h0 hmono hℓ hG hG0).isSc1

end Sc

end GWMemoir.SobAlg.CompC1
