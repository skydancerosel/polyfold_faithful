import GWMemoir.SaQFredJVEOne

/-!
# Prop 4.12 (1) for `i = 1`: sc-smoothness on `B_{1/2} ⊕ E ⊕ F¹`, and `L¹_a` on level `m + 1`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (1) (p. 107)
and its proof (pp. 165–168).

**What (1) asserts for `i = 1`.**  The map `B_{1/2} ⊕ E ⊕ F¹ → F¹`, `(a, u, η) ↦ L_a(u) η`, is
sc-smooth, where `F¹` is the shifted scale, `(F¹)_m = F_{m+1}`: on level `m` the point `u` lies
in `E_m` and `η` in `F_{m+1}`, and the product lies in `F_{m+1}` by Thm 5.7 (2) (p. 164).

**How it is proved here.**  On level `m` the map is `L¹_a(u) η = M¹(T_a u) η`
(`saQJVE_L1`), with `M¹(c, r) = [(g_i) ↦ Σ_i ã_{k i}(c + r) g_i]` for `r` in `H^{3+m,δ_m}` and
`g_i` in `H^{2+(m+1),δ_{m+1}}` (`saQJVE_M1`, built from the product with two weights).

* `M¹` is `C^∞` on every level (`saQJVF_contDiff_mulOp`) and is given by the same pointwise
  formula on every level, so it commutes with the level inclusions (`saQJVF_M1_toBase`).  Hence
  `(z, g) ↦ M¹(z) g` is sc-smooth on `(ℝⁿ ⊕ (H^{3+m,δ_m})ⁿ) ⊕ (F¹)^{n ⊕ n}`
  (`saQJVF_M1_isScSmooth`).
* With the sc-smooth family `(a, v) ↦ T_a v` of the extended gluings (`saQJVCZ_T_isScSmooth`),
  the chain rule gives the sc-smoothness of `(a, u, η) ↦ L¹_a(u) η` on
  `{|a| < 1/2} ⊕ (blocks ⊕ (F¹)^{n ⊕ n})`, on both halves of the neck
  (`saQJVF_prop412_one_sc_disk`).

**`L¹_a` on level `m + 1`.**  For `u` on level `m + 1`, `L¹_a(ι u)` on level `m` is the
level-`(m + 1)` operator `L_a(u)` (`saQJVF_L1_incl`); for the sc-smooth maps, the level-`m` map
of `(a, u, η) ↦ L¹_a(u) η` at `ι u` is the level-`(m + 1)` map of `(a, u, η) ↦ L_a(u) η` of
`saQJVCZ_prop412_LP_disk` at `u` (`saQJVF_levelMap_L1_incl`).

## Main results

* **`saQJVF_prop412_one_sc_disk`**: for every section atlas and on both halves,
  `(a, u, η) ↦ L¹_a(u) η` is sc-smooth on `{|a| < 1/2} ⊕ (blocks ⊕ (F¹)^{n ⊕ n})`; on level
  `m` it is `L¹_a(u)` with the extended gluings, at `a = 0` the neck blocks; through the
  inclusion `F¹ → F` it is the map `(a, u, η) ↦ L_a(u) η` of `saQJVCZ_prop412_LP_disk`.
* **`saQJVF_prop412_one_full`**: Prop 4.12 (1) for `i = 1` in full: the sc-smoothness above, and
  the estimate of `saQJVE_prop412_one_disk_L1` for its level maps, with one `ρ` for all `a`.
* **`saQJVF_L1_incl`**, **`saQJVF_levelMap_L1_incl`**: `L¹_a(ι u)` is the level-`(m + 1)`
  operator `L_a(u)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold NNReal
open Polyfold Polyfold.CylinderSobolev GWMemoir.SobAlg GWMemoir.SobCompN GWMemoir.SobCompNC1
open GWMemoir.Neck (Zs famMap famDom δ_nonneg val_toBaseOff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The multiplication with two weights is `C^∞` -/

section Smooth

variable {n : ℕ} {σ δ : ℝ} {k j : ℕ} (hk : 3 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k) (hσ : 0 ≤ σ)
  (hδ : 0 ≤ δ)

/-- **`z ↦ [g ↦ a(c + r) g]` is `C^∞`** on `ℝⁿ × (H^{k,σ})ⁿ`, as operators on `H^{j,δ}`. -/
theorem saQJVF_contDiff_mul1 {a : (Fin n → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (saQJVE_mul1 hk hj hjk hσ hδ ha) := by
  have h1 : ContDiff ℝ ∞ (fun z : (Fin n → ℝ) × (Fin n → H k hσ) => a z.1) :=
    ha.comp contDiff_fst
  exact (h1.smul contDiff_const).add
    ((saQJVE_mulMix hk hj hjk hσ hδ).contDiff.comp (sobCompNCk_shift_contDiff hk hσ ha))

/-- **`z ↦ [(g_i) ↦ Σ_i a_i(c + r) g_i]` is `C^∞`**. -/
theorem saQJVF_contDiff_mulOp {ι : Type*} [Fintype ι] {a : ι → (Fin n → ℝ) → ℝ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) : ContDiff ℝ ∞ (saQJVE_mulOp hk hj hjk hσ hδ ha) := by
  have h : ContDiff ℝ ∞ fun z : (Fin n → ℝ) × (Fin n → H k hσ) =>
      ∑ i, saQJV_prj hδ i (saQJVE_mul1 hk hj hjk hσ hδ (ha i) z) :=
    ContDiff.sum fun i _ => (saQJV_prj hδ i).contDiff.comp
      (saQJVF_contDiff_mul1 hk hj hjk hσ hδ (ha i))
  exact h

end Smooth

/-! ## 2. The scale `F¹` and the operator family `M¹` on it -/

section M1

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))

/-- **The scale `F¹`** on one coordinate block: `(F¹)_m = (H^{2+(m+1),δ_{m+1}})^{n ⊕ n}`, the
shift of `F = (H^{2+m,δ_m})^{n ⊕ n}`. -/
abbrev saQJVF_GS1 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ScBanach :=
  finPiSc fun _ : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) => (Zs δ h0 hmono 2).shift

/-- The domain scale of `M¹`: `(ℝⁿ ⊕ (H^{3+m,δ_m})ⁿ) ⊕ F¹`. -/
abbrev saQJVF_MS1 : ScBanach := (saQJVB_TS δ h0 hmono E).prod (saQJVF_GS1 δ h0 hmono E)

/-- `M¹` on level `0`, as a map on the scale. -/
def saQJVF_M1map (x : (saQJVF_MS1 δ h0 hmono (E := E)) 0) : (Zs δ h0 hmono 2).shift 0 :=
  saQJVE_M1 J q δ h0 hmono 0 k x.1 x.2

/-- The values are kept by the inclusions of the shifted scale. -/
lemma saQJVF_val_shift_toBase (j : ℕ) : ∀ (m : ℕ) (u : (Zs δ h0 hmono j).shift m),
    H.val ((Zs δ h0 hmono j).shift.toBase m u) = H.val u
  | 0, _ => rfl
  | m + 1, u => by
    rw [ScScale.toBase_succ, saQJVF_val_shift_toBase j m]; rfl

lemma saQJVF_GS1_toBase (m : ℕ) (g : (saQJVF_GS1 δ h0 hmono E) m) :
    (saQJVF_GS1 δ h0 hmono E).toBase m g =
      ((fun i => (Zs δ h0 hmono 2).shift.toBase m (g i)) : (saQJVF_GS1 δ h0 hmono E) 0) :=
  finPiScale_toBase _ m g

/-- **`M¹` commutes with the level inclusions.** -/
theorem saQJVF_M1_toBase (m : ℕ) (z : (saQJVB_TS δ h0 hmono E) m)
    (g : (saQJVF_GS1 δ h0 hmono E) m) :
    (Zs δ h0 hmono 2).shift.toBase m (saQJVE_M1 J q δ h0 hmono m k z g) =
      saQJVE_M1 J q δ h0 hmono 0 k ((saQJVB_TS δ h0 hmono E).toBase m z)
        ((saQJVF_GS1 δ h0 hmono E).toBase m g) := by
  rw [saQJVB_TS_toBase, saQJVF_GS1_toBase]
  have hv : ∀ (u : (Zs δ h0 hmono 3) m),
      H.val ((Zs δ h0 hmono 3).toBase m u) = H.val u := fun u => val_toBaseOff 3 δ h0 hmono m u
  have hw : ∀ (u : (Zs δ h0 hmono 2).shift m),
      H.val ((Zs δ h0 hmono 2).shift.toBase m u) = H.val u :=
    fun u => saQJVF_val_shift_toBase δ h0 hmono 2 m u
  have h1 : (H.val (saQJVE_M1 J q δ h0 hmono m k z g) : ℝ × ℝ → ℝ) =ᵐ[cyl] _ :=
    saQJVE_val_mulOp _ _ _ _ _ _ z g
  have h2 : (H.val (saQJVE_M1 J q δ h0 hmono 0 k
      ((z.1, fun l => (Zs δ h0 hmono 3).toBase m (z.2 l)) : (saQJVB_TS δ h0 hmono E) 0)
      (fun i => (Zs δ h0 hmono 2).shift.toBase m (g i))) : ℝ × ℝ → ℝ) =ᵐ[cyl] _ :=
    saQJVE_val_mulOp _ _ _ _ _ _ _ _
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [h1, h2] with x h1 h2
  change H.val ((Zs δ h0 hmono 2).shift.toBase m _) x = H.val _ x
  erw [hw, h1, h2]
  simp only [hv, hw]

lemma saQJVF_M1map_toBase (m : ℕ) (x : (saQJVF_MS1 δ h0 hmono (E := E)) m) :
    (Zs δ h0 hmono 2).shift.toBase m (saQJVE_M1 J q δ h0 hmono m k x.1 x.2) =
      saQJVF_M1map J q δ h0 hmono k ((saQJVF_MS1 δ h0 hmono (E := E)).toBase m x) := by
  rw [saQJVF_M1_toBase]
  unfold saQJVF_M1map
  rw [ScBanach.prod_toBase (saQJVB_TS δ h0 hmono E) (saQJVF_GS1 δ h0 hmono E) m x]

/-- The level-`m` map of `M¹` on the scale is `M¹_m`. -/
theorem saQJVF_levelMap_M1 (m : ℕ) (x : (saQJVF_MS1 δ h0 hmono (E := E)) m) :
    levelMap (saQJVF_M1map J q δ h0 hmono k) m x = saQJVE_M1 J q δ h0 hmono m k x.1 x.2 :=
  levelMap_eq_of_toBase_eq (saQJVF_M1map_toBase J q δ h0 hmono k m x)

/-- **`(z, g) ↦ M¹(z) g` is sc-smooth** on `(ℝⁿ ⊕ (H^{3+m,δ_m})ⁿ) ⊕ F¹`. -/
theorem saQJVF_M1_isScSmooth :
    IsScSmooth (univ : Set ((saQJVF_MS1 δ h0 hmono (E := E)) 0))
      (saQJVF_M1map J q δ h0 hmono k) := by
  refine IsScSmooth.of_contDiffOn_levels (isScDomain_univ _)
    (fun m x _ => ⟨_, saQJVF_M1map_toBase J q δ h0 hmono k m x⟩) fun m => ?_
  rw [funext (saQJVF_levelMap_M1 J q δ h0 hmono k m)]
  have hM : ContDiff ℝ ∞ (saQJVE_M1 J q δ h0 hmono m k) := saQJVF_contDiff_mulOp _ _ _ _ _ _
  exact ((hM.comp contDiff_fst).clm_apply contDiff_snd).contDiffOn

end M1

/-! ## 3. The domain `W ⊕ (blocks ⊕ F¹)` and the chain rule -/

section Chain

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The domain `W ⊕ E ⊕ F¹`** of `(a, u, η) ↦ L_a(u) η` for `i = 1`: on level `m`, a parameter
in `W`, a level-`m` block `u` and `η ∈ (H^{2+(m+1),δ_{m+1}})^{n ⊕ n}`. -/
abbrev saQJVF_DL1 (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ScBanach :=
  (ScBanach.const W).prod ((blocks A δ h0 hmono).prod (saQJVF_GS1 δ h0 hmono E))

/-- `(p, (v, g)) ↦ (p, v)`. -/
def saQJVF_prL1 : ScOperator (saQJVF_DL1 δ h0 hmono (A := A) W)
    ((ScBanach.const W).prod (blocks A δ h0 hmono)) where
  lvl _ := (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  incl_comm _ _ := rfl

/-- `(p, (v, g)) ↦ g`. -/
def saQJVF_prL2 : ScOperator (saQJVF_DL1 δ h0 hmono (A := A) W) (saQJVF_GS1 δ h0 hmono E) where
  lvl _ := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  incl_comm _ _ := rfl

lemma saQJVF_DL1_toBase (m : ℕ) (x : (saQJVF_DL1 δ h0 hmono (A := A) W) m) :
    (saQJVF_DL1 δ h0 hmono (A := A) W).toBase m x =
      ((x.1, ((blocks A δ h0 hmono).toBase m x.2.1, (saQJVF_GS1 δ h0 hmono E).toBase m x.2.2)) :
        (saQJVF_DL1 δ h0 hmono (A := A) W) 0) := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase, ScBanach.prod_toBase]

variable (cutF : ℂ → Fin (Module.finrank ℝ E) → ScOperator (blocks A δ h0 hmono) (Zs δ h0 hmono 3))

/-- **`(a, v, g) ↦ L¹_a(v) g`** on level `0`, for a family of cut-offs in `a ∈ ℂ`. -/
def saQJVF_L1map (x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) 0) : (Zs δ h0 hmono 2).shift 0 :=
  saQJVE_L1 J q δ h0 hmono 0 k (fun l => cutF x.1 l 0) x.2.1 x.2.2

variable {B : Set ℂ} {cutF}

/-- **The chain rule**: `(a, v, g) ↦ L¹_a(v) g` is sc-smooth on `B ⊕ (blocks ⊕ F¹)` when each
coordinate of the cut-offs is sc-smooth on `B ⊕ blocks`. -/
theorem saQJVF_L1_isScSmooth (hB : IsOpen B)
    (h : ∀ l, IsScSmooth (famDom (blocks A δ h0 hmono) B) (famMap fun p => cutF p l)) :
    IsScSmooth {x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) 0 | x.1 ∈ B}
      (saQJVF_L1map J q δ h0 hmono k cutF) := by
  have hT := saQJVCZ_T_isScSmooth δ h0 hmono hB h
  have hT' := isScDomain_famDom (X := blocks A δ h0 hmono) hB
  have hU : IsScDomain (saQJVF_DL1 δ h0 hmono (A := A) ℂ) {x | x.1 ∈ B} :=
    isScDomain_famDom hB
  have h1 := IsScSmooth.comp hU hT' hT ((saQJVF_prL1 δ h0 hmono).isScSmooth hU)
    fun x hx => hx
  have h2 := (saQJVF_prL2 δ h0 hmono (A := A) (W := ℂ)).isScSmooth hU
  have h := IsScSmooth.comp hU (isScDomain_univ _) (saQJVF_M1_isScSmooth J q δ h0 hmono k)
    (h1.scPair hU h2) (mapsTo_univ _ _)
  exact IsScSmooth.congr hU (fun _ _ => rfl) h

variable (cutF)

/-- On level `m`, the map `(a, v, g) ↦ L¹_a(v) g` is `L¹_a(v) g` with the level-`m` cut-offs. -/
theorem saQJVF_levelMap_L1 (m : ℕ) (x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m) :
    levelMap (saQJVF_L1map J q δ h0 hmono k cutF) m x =
      saQJVE_L1 J q δ h0 hmono m k (fun l => cutF x.1 l m) x.2.1 x.2.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [saQJVF_DL1_toBase]
  change (Zs δ h0 hmono 2).shift.toBase m (saQJVE_M1 J q δ h0 hmono m k
      (saQJVB_TSc δ h0 hmono (cutF x.1) m x.2.1) x.2.2) = saQJVE_M1 J q δ h0 hmono 0 k
      (saQJVB_TSc δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2.1))
      ((saQJVF_GS1 δ h0 hmono E).toBase m x.2.2)
  rw [saQJVF_M1_toBase, ScOperator.toBase_comm]

end Chain

/-! ## 4. `L¹_a(ι u)` is the level-`(m + 1)` operator `L_a(u)` -/

section Incl

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}

/-- **`L¹_a(ι u) = L_a(u)` on level `m + 1`**: for a family of sc-operators `cut` and a block
`u` on level `m + 1`, the operator `L¹_a` built on level `m` at `ι u` is the operator `L_a`
built on level `m + 1` at `u`, both acting on `F_{m+1}`. -/
theorem saQJVF_L1_incl
    (cut : Fin (Module.finrank ℝ E) → ScOperator (blocks A δ h0 hmono) (Zs δ h0 hmono 3))
    (m : ℕ) (u : (blocks A δ h0 hmono) (m + 1))
    (g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono (m + 1) 2) :
    saQJVE_L1 J q δ h0 hmono m k (fun l => cut l m) ((blocks A δ h0 hmono).incl m u) g =
      saQJV_L J q δ h0 hmono (m + 1) k (fun l => cut l (m + 1)) u g := by
  refine valCLM_injective (Lp.ext ?_)
  filter_upwards [saQJVE_val_L1 J q δ h0 hmono m k (fun l => cut l m)
      ((blocks A δ h0 hmono).incl m u) g,
    saQJV_val_L J q δ h0 hmono (m + 1) k (fun l => cut l (m + 1)) u g] with x e1 e2
  change H.val (saQJVE_L1 J q δ h0 hmono m k (fun l => cut l m)
      ((blocks A δ h0 hmono).incl m u) g) x =
    H.val (saQJV_L J q δ h0 hmono (m + 1) k (fun l => cut l (m + 1)) u g) x
  rw [e1, e2]
  have hc : ∀ l, H.val (cut l m ((blocks A δ h0 hmono).incl m u)) x =
      H.val (cut l (m + 1) u) x := fun l =>
    (congrArg (fun w : (Zs δ h0 hmono 3) m => H.val w x) ((cut l).incl_comm m u)).symm.trans rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 3
  funext l
  exact hc l

variable (cutF : ℂ → Fin (Module.finrank ℝ E) → ScOperator (blocks A δ h0 hmono) (Zs δ h0 hmono 3))

/-- **The same for the sc-smooth maps**: the level-`m` map of `(a, u, η) ↦ L¹_a(u) η` at `ι u`
is the level-`(m + 1)` map of `(a, u, η) ↦ L_a(u) η` at `u`, for `u` on level `m + 1` and
`η ∈ F_{m+1}`. -/
theorem saQJVF_levelMap_L1_incl (m : ℕ) (a : ℂ) (u : (blocks A δ h0 hmono) (m + 1))
    (g : (saQJVF_GS1 δ h0 hmono E) m) :
    levelMap (saQJVF_L1map J q δ h0 hmono k cutF) m
        ((a, ((blocks A δ h0 hmono).incl m u, g)) : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m) =
      levelMap (saQJVCZ_Lmap J q δ h0 hmono k cutF) (m + 1)
        ((a, (u, g)) : (saQJVB_DL δ h0 hmono (A := A) ℂ) (m + 1)) := by
  rw [saQJVF_levelMap_L1, saQJVCZ_levelMap_L]
  exact saQJVF_L1_incl J q δ h0 hmono k (cutF a) m u g

/-- **Through the inclusion `F¹ → F`** the level-`m` map of `(a, u, η) ↦ L¹_a(u) η` is the
level-`m` map of `(a, u, η) ↦ L_a(u) η`: `ι (L¹_a(u) η) = L_a(u)(ι η)`. -/
theorem saQJVF_incl_levelMap_L1 (m : ℕ) (x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m) :
    saQJVE_incl δ h0 hmono m (levelMap (saQJVF_L1map J q δ h0 hmono k cutF) m x) =
      levelMap (saQJVCZ_Lmap J q δ h0 hmono k cutF) m
        ((x.1, (x.2.1, fun i => saQJVE_incl δ h0 hmono m (x.2.2 i))) :
          (saQJVB_DL δ h0 hmono (A := A) ℂ) m) := by
  rw [saQJVF_levelMap_L1, saQJVCZ_levelMap_L]
  exact saQJVE_incl_L1 J q δ h0 hmono m k _ x.2.1 x.2.2

end Incl

/-! ## 5. Prop 4.12 (1) for `i = 1` on the disk `{|a| < 1/2}` -/

section Main

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

/-- At `a = 0` the extended gluings on level `m` are the neck blocks, on both halves. -/
lemma saQJVF_cutF_zero (m : ℕ) :
    ((fun l => saQJVCZ_cutXF δ h0 hmono A 0 l m) =
      fun l => neckWL δ h0 hmono m (glNodeX A, l)) ∧
    ((fun l => saQJVCZ_cutYF δ h0 hmono A 0 l m) =
      fun l => neckWL δ h0 hmono m (glNodeY A, l)) :=
  ⟨funext fun l => saQJVD_cutXF_lvl_of_not δ h0 hmono m A saQJVD_zero_not_mem l,
    funext fun l => saQJVD_cutYF_lvl_of_not δ h0 hmono m A saQJVD_zero_not_mem l⟩

/-- **Prop 4.12 (1), the sc-smoothness for `i = 1`, on the disk, both halves**: for every
section atlas, `(a, u, η) ↦ L¹_a(u) η` is sc-smooth on
`{|a| < 1/2} ⊕ (blocks ⊕ F¹)`, `F¹` the shift of `F = (H^{2+m,δ_m})^{n ⊕ n}`, on the `x` and on
the `y` half, with the extended gluings.  On level `m` it is `L¹_a(u) η` with the level-`m`
extended gluings, at `a = 0` with the neck blocks `w_{jx,l}`, `w_{jy,l}`; through the inclusion
`ι : F¹ → F` it is the map `(a, u, η) ↦ L_a(u) η` of `saQJVCZ_prop412_LP_disk`. -/
theorem saQJVF_prop412_one_sc_disk :
    (IsScSmooth {x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) 0 | ‖x.1‖ < 1 / 2}
        (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) ∧
      (∀ m (x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m),
        levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m x =
          saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2) ∧
      (∀ m (x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m), x.1 = 0 →
        levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m x =
          saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l))
            x.2.1 x.2.2) ∧
      ∀ m (x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m),
        saQJVE_incl δ h0 hmono m
            (levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m x) =
          levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
            ((x.1, (x.2.1, fun i => saQJVE_incl δ h0 hmono m (x.2.2 i))) :
              (saQJVB_DL δ h0 hmono (A := A) ℂ) m)) ∧
    (IsScSmooth {x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) 0 | ‖x.1‖ < 1 / 2}
        (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) ∧
      (∀ m (x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m),
        levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m x =
          saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2) ∧
      (∀ m (x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m), x.1 = 0 →
        levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m x =
          saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
            x.2.1 x.2.2) ∧
      ∀ m (x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m),
        saQJVE_incl δ h0 hmono m
            (levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m x) =
          levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
            ((x.1, (x.2.1, fun i => saQJVE_incl δ h0 hmono m (x.2.2 i))) :
              (saQJVB_DL δ h0 hmono (A := A) ℂ) m)) := by
  have hB := isOpen_ballπ (ContinuousLinearMap.id ℝ ℂ)
  have hcX := fun l => saQJVCZ_cutXE_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A)
    (glNodeY A) l
  have hcY := fun l => saQJVCZ_cutYE_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A)
    (glNodeY A) l
  refine ⟨⟨saQJVF_L1_isScSmooth J q δ h0 hmono k hB hcX,
      saQJVF_levelMap_L1 J q δ h0 hmono k _, fun m x hx => ?_,
      saQJVF_incl_levelMap_L1 J q δ h0 hmono k _⟩,
    ⟨saQJVF_L1_isScSmooth J q δ h0 hmono k hB hcY,
      saQJVF_levelMap_L1 J q δ h0 hmono k _, fun m x hx => ?_,
      saQJVF_incl_levelMap_L1 J q δ h0 hmono k _⟩⟩
  · rw [saQJVF_levelMap_L1, hx, (saQJVF_cutF_zero δ h0 hmono A m).1]
  · rw [saQJVF_levelMap_L1, hx, (saQJVF_cutF_zero δ h0 hmono A m).2]

/-- **Prop 4.12 (1) for `i = 1` in full, on the disk, both halves**: for every section atlas the
map `(a, u, η) ↦ L¹_a(u) η` is sc-smooth on `{|a| < 1/2} ⊕ (blocks ⊕ F¹)` (on the `x` and the
`y` half), and given a level `m`, a bound `ρ₀` and `ε > 0` there is `ρ > 0` such that for every
atlas, every `a ∈ ℂ` (`a = 0` included), all level-`m` blocks `u₀, u` with `‖u₀‖ ≤ ρ₀` and
`‖u - u₀‖ < ρ` and every `η ∈ F¹_m = F_{m+1}`, the level-`m` maps satisfy
`‖L¹_a(u) η - L¹_a(u₀) η‖_{F_{m+1}} ≤ ε ‖η‖_{F_{m+1}}`. -/
theorem saQJVF_prop412_one_full (m : ℕ) (ρ₀ ε : ℝ) (hε : 0 < ε) :
    (∀ A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)),
      IsScSmooth {x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) 0 | ‖x.1‖ < 1 / 2}
          (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) ∧
        IsScSmooth {x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) 0 | ‖x.1‖ < 1 / 2}
          (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A))) ∧
    ∃ ρ > 0, ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ),
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      ∀ g : (saQJVF_GS1 δ h0 hmono E) m,
        ‖levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
              ((a, (u, g)) : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m) -
            levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
              ((a, (u₀, g)) : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m)‖ ≤ ε * ‖g‖ ∧
        ‖levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
              ((a, (u, g)) : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m) -
            levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
              ((a, (u₀, g)) : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m)‖ ≤ ε * ‖g‖ := by
  refine ⟨fun A => ⟨(saQJVF_prop412_one_sc_disk J q δ h0 hmono k A).1.1,
    (saQJVF_prop412_one_sc_disk J q δ h0 hmono k A).2.1⟩, ?_⟩
  obtain ⟨ρ, hρ, h⟩ := saQJVE_prop412_one_disk_L1 J q δ h0 hmono m k ρ₀ ε hε
  refine ⟨ρ, hρ, fun A a u₀ u hu₀ hu g => ?_⟩
  rw [saQJVF_levelMap_L1, saQJVF_levelMap_L1, saQJVF_levelMap_L1, saQJVF_levelMap_L1]
  exact (h A a u₀ u hu₀ hu).2 g

end Main

end GWMemoir
