import GWMemoir.SaQFredJVBBlk

/-!
# Prop 4.12 (2) jointly in `a`: the operator family `M` and its derivative on the scale

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2) (p. 107)
and its proof (pp. 168–169).

On level `m`, `M(c, r) = [(g_i) ↦ Σ_i ã_{k i}(c + r) g_i]` (`saQJV_M`) is `C^∞` in `(c, r)`
(`saQJVCk_contDiff_mulOp`), and so is its derivative `DM = saQJV_dM`.  Both are given by the
same pointwise formulas on every level (`saQJV_val_mulOp`, `saQJV_val_dmulOp`), so they commute
with the level inclusions:

* `saQJVB_M_toBase`, `saQJVB_dM_toBase`: `ι_m (M_m(z) g) = M_0(ι_m z)(ι_m g)` and the same for
  `DM`, with `ι_m` the inclusion of level `m` into level `0`;
* `saQJVB_contDiff_dM`: `DM = fderiv M` is `C^∞` on every level;
* **`saQJVB_M_isScSmooth`**: `(z, g) ↦ M(z) g` is sc-smooth on
  `(ℝⁿ ⊕ (H^{3+m,δ_m})ⁿ) ⊕ (H^{2+m,δ_m})^{n ⊕ n}`, and
  **`saQJVB_dM_isScSmooth`**: `(z, ẑ, g) ↦ DM(z) ẑ g` is sc-smooth on
  `((ℝⁿ ⊕ (H^{3+m,δ_m})ⁿ) ⊕ (ℝⁿ ⊕ (H^{3+m,δ_m})ⁿ)) ⊕ (H^{2+m,δ_m})^{n ⊕ n}`
  (`IsScSmooth.of_contDiffOn_levels`); their level-`m` maps are `M_m`, `DM_m`
  (`saQJVB_levelMap_M`, `saQJVB_levelMap_dM`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (Zs δ_nonneg val_toBaseOff)

noncomputable section

namespace GWMemoir

section M

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))

/-- The domain scale of `M`: `(ℝⁿ ⊕ (H^{3+m,δ_m})ⁿ) ⊕ (H^{2+m,δ_m})^{n ⊕ n}`. -/
abbrev saQJVB_MS : ScBanach := (saQJVB_TS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)

/-- The domain scale of `DM`. -/
abbrev saQJVB_dMS : ScBanach :=
  ((saQJVB_TS δ h0 hmono E).prod (saQJVB_TS δ h0 hmono E)).prod (saQJVB_GS δ h0 hmono E)

/-- `M` on level `0`, as a map on the scale. -/
def saQJVB_Mmap (x : (saQJVB_MS δ h0 hmono (E := E)) 0) : (Zs δ h0 hmono 2) 0 :=
  saQJV_M J q δ h0 hmono 0 k x.1 x.2

/-- `DM` on level `0`, as a map on the scale. -/
def saQJVB_dMmap (x : (saQJVB_dMS δ h0 hmono (E := E)) 0) : (Zs δ h0 hmono 2) 0 :=
  saQJV_dM J q δ h0 hmono 0 k x.1.1 x.1.2 x.2

lemma saQJVB_TS_toBase (m : ℕ) (z : (saQJVB_TS δ h0 hmono E) m) :
    (saQJVB_TS δ h0 hmono E).toBase m z =
      ((z.1, fun l => (Zs δ h0 hmono 3).toBase m (z.2 l)) : (saQJVB_TS δ h0 hmono E) 0) := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]
  exact Prod.ext rfl (finPiScale_toBase _ m z.2)

lemma saQJVB_GS_toBase (m : ℕ) (g : (saQJVB_GS δ h0 hmono E) m) :
    (saQJVB_GS δ h0 hmono E).toBase m g =
      ((fun i => (Zs δ h0 hmono 2).toBase m (g i)) : (saQJVB_GS δ h0 hmono E) 0) :=
  finPiScale_toBase _ m g

/-- **`M` commutes with the level inclusions.** -/
theorem saQJVB_M_toBase (m : ℕ) (z : (saQJVB_TS δ h0 hmono E) m)
    (g : (saQJVB_GS δ h0 hmono E) m) :
    (Zs δ h0 hmono 2).toBase m (saQJV_M J q δ h0 hmono m k z g) =
      saQJV_M J q δ h0 hmono 0 k ((saQJVB_TS δ h0 hmono E).toBase m z)
        ((saQJVB_GS δ h0 hmono E).toBase m g) := by
  rw [saQJVB_TS_toBase, saQJVB_GS_toBase]
  have hv : ∀ (j : ℕ) (u : (Zs δ h0 hmono j) m),
      H.val ((Zs δ h0 hmono j).toBase m u) = H.val u := fun j u => val_toBaseOff j δ h0 hmono m u
  have h1 : (H.val (saQJV_M J q δ h0 hmono m k z g) : ℝ × ℝ → ℝ) =ᵐ[cyl] _ :=
    saQJV_val_mulOp _ _ _ _ _ z g
  have h2 : (H.val (saQJV_M J q δ h0 hmono 0 k
      ((z.1, fun l => (Zs δ h0 hmono 3).toBase m (z.2 l)) : (saQJVB_TS δ h0 hmono E) 0)
      (fun i => (Zs δ h0 hmono 2).toBase m (g i))) : ℝ × ℝ → ℝ) =ᵐ[cyl] _ :=
    saQJV_val_mulOp _ _ _ _ _ _ _
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [h1, h2] with x h1 h2
  change H.val ((Zs δ h0 hmono 2).toBase m _) x = H.val _ x
  erw [hv, h1, h2]
  simp only [hv]

/-- **`DM` commutes with the level inclusions.** -/
theorem saQJVB_dM_toBase (m : ℕ) (z w : (saQJVB_TS δ h0 hmono E) m)
    (g : (saQJVB_GS δ h0 hmono E) m) :
    (Zs δ h0 hmono 2).toBase m (saQJV_dM J q δ h0 hmono m k z w g) =
      saQJV_dM J q δ h0 hmono 0 k ((saQJVB_TS δ h0 hmono E).toBase m z)
        ((saQJVB_TS δ h0 hmono E).toBase m w) ((saQJVB_GS δ h0 hmono E).toBase m g) := by
  rw [saQJVB_TS_toBase, saQJVB_TS_toBase, saQJVB_GS_toBase]
  have hv : ∀ (j : ℕ) (u : (Zs δ h0 hmono j) m),
      H.val ((Zs δ h0 hmono j).toBase m u) = H.val u := fun j u => val_toBaseOff j δ h0 hmono m u
  have h1 : (H.val (saQJV_dM J q δ h0 hmono m k z w g) : ℝ × ℝ → ℝ) =ᵐ[cyl] _ :=
    saQJV_val_dmulOp _ _ _ _ _ z w g
  have h2 : (H.val (saQJV_dM J q δ h0 hmono 0 k
      ((z.1, fun l => (Zs δ h0 hmono 3).toBase m (z.2 l)) : (saQJVB_TS δ h0 hmono E) 0)
      ((w.1, fun l => (Zs δ h0 hmono 3).toBase m (w.2 l)) : (saQJVB_TS δ h0 hmono E) 0)
      (fun i => (Zs δ h0 hmono 2).toBase m (g i))) : ℝ × ℝ → ℝ) =ᵐ[cyl] _ :=
    saQJV_val_dmulOp _ _ _ _ _ _ _ _
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [h1, h2] with x h1 h2
  change H.val ((Zs δ h0 hmono 2).toBase m _) x = H.val _ x
  erw [hv, h1, h2]
  simp only [hv]

/-- `DM = fderiv M`. -/
lemma saQJVB_fderiv_M (m : ℕ) :
    fderiv ℝ (saQJV_M J q δ h0 hmono m k) = saQJV_dM J q δ h0 hmono m k :=
  funext fun z => (saQJV_hasFDerivAt_M J q δ h0 hmono m k z).fderiv

/-- **`DM` is `C^∞`** on every level. -/
theorem saQJVB_contDiff_dM (m : ℕ) : ContDiff ℝ ∞ (saQJV_dM J q δ h0 hmono m k) := by
  rw [← saQJVB_fderiv_M]
  have hM : ContDiff ℝ ∞ (saQJV_M J q δ h0 hmono m k) := saQJVCk_contDiff_mulOp _ _ _ _ _
  exact (contDiff_infty_iff_fderiv.1 hM).2

lemma saQJVB_Mmap_toBase (m : ℕ) (x : (saQJVB_MS δ h0 hmono (E := E)) m) :
    (Zs δ h0 hmono 2).toBase m (saQJV_M J q δ h0 hmono m k x.1 x.2) =
      saQJVB_Mmap J q δ h0 hmono k ((saQJVB_MS δ h0 hmono (E := E)).toBase m x) := by
  rw [saQJVB_M_toBase]
  unfold saQJVB_Mmap
  rw [ScBanach.prod_toBase (saQJVB_TS δ h0 hmono E) (saQJVB_GS δ h0 hmono E) m x]

lemma saQJVB_dMmap_toBase (m : ℕ) (x : (saQJVB_dMS δ h0 hmono (E := E)) m) :
    (Zs δ h0 hmono 2).toBase m (saQJV_dM J q δ h0 hmono m k x.1.1 x.1.2 x.2) =
      saQJVB_dMmap J q δ h0 hmono k ((saQJVB_dMS δ h0 hmono (E := E)).toBase m x) := by
  rw [saQJVB_dM_toBase]
  unfold saQJVB_dMmap
  rw [ScBanach.prod_toBase ((saQJVB_TS δ h0 hmono E).prod (saQJVB_TS δ h0 hmono E))
    (saQJVB_GS δ h0 hmono E) m x,
    ScBanach.prod_toBase (saQJVB_TS δ h0 hmono E) (saQJVB_TS δ h0 hmono E) m x.1]

/-- The level-`m` map of `M` on the scale is `M_m`. -/
theorem saQJVB_levelMap_M (m : ℕ) (x : (saQJVB_MS δ h0 hmono (E := E)) m) :
    levelMap (saQJVB_Mmap J q δ h0 hmono k) m x = saQJV_M J q δ h0 hmono m k x.1 x.2 :=
  levelMap_eq_of_toBase_eq (saQJVB_Mmap_toBase J q δ h0 hmono k m x)

/-- The level-`m` map of `DM` on the scale is `DM_m`. -/
theorem saQJVB_levelMap_dM (m : ℕ) (x : (saQJVB_dMS δ h0 hmono (E := E)) m) :
    levelMap (saQJVB_dMmap J q δ h0 hmono k) m x =
      saQJV_dM J q δ h0 hmono m k x.1.1 x.1.2 x.2 :=
  levelMap_eq_of_toBase_eq (saQJVB_dMmap_toBase J q δ h0 hmono k m x)

/-- **`(z, g) ↦ M(z) g` is sc-smooth.** -/
theorem saQJVB_M_isScSmooth :
    IsScSmooth (univ : Set ((saQJVB_MS δ h0 hmono (E := E)) 0))
      (saQJVB_Mmap J q δ h0 hmono k) := by
  refine IsScSmooth.of_contDiffOn_levels (isScDomain_univ _)
    (fun m x _ => ⟨_, saQJVB_Mmap_toBase J q δ h0 hmono k m x⟩) fun m => ?_
  rw [funext (saQJVB_levelMap_M J q δ h0 hmono k m)]
  have hM : ContDiff ℝ ∞ (saQJV_M J q δ h0 hmono m k) := saQJVCk_contDiff_mulOp _ _ _ _ _
  exact ((hM.comp contDiff_fst).clm_apply contDiff_snd).contDiffOn

/-- **`(z, ẑ, g) ↦ DM(z) ẑ g` is sc-smooth.** -/
theorem saQJVB_dM_isScSmooth :
    IsScSmooth (univ : Set ((saQJVB_dMS δ h0 hmono (E := E)) 0))
      (saQJVB_dMmap J q δ h0 hmono k) := by
  refine IsScSmooth.of_contDiffOn_levels (isScDomain_univ _)
    (fun m x _ => ⟨_, saQJVB_dMmap_toBase J q δ h0 hmono k m x⟩) fun m => ?_
  rw [funext (saQJVB_levelMap_dM J q δ h0 hmono k m)]
  exact ((((saQJVB_contDiff_dM J q δ h0 hmono k m).comp
    (contDiff_fst.comp contDiff_fst)).clm_apply (contDiff_snd.comp contDiff_fst)).clm_apply
      contDiff_snd).contDiffOn

end M

end GWMemoir
