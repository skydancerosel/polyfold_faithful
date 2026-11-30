import GWMemoir.SaQFredJVBMul
import GWMemoir.GlueKScSmoothConj

/-!
# Prop 4.12 (2) for `P`: `(a, u, û, η) ↦ DL_a(u) û · η` is sc-smooth jointly in `a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2) (p. 107)
and its proof (pp. 168–169), for the term `P` of `GWMemoir.SaQFredJV`.

On level `m`, `L_a(v) = M(T_a v)`, `DL_a(v) v̂ · g = DM(T_a v)(T_a v̂) g` and
`P_a(v) = M(T_a v)(D_a v)` (`SaQFredJVC1N.lean`).  `SaQFredJVBBlk.lean` shows that
`(R, ϑ, v) ↦ T_a v` and `(R, ϑ, v) ↦ D_a v` are sc-smooth, and `SaQFredJVBMul.lean` that
`(z, g) ↦ M(z) g` and `(z, ẑ, g) ↦ DM(z) ẑ g` are sc-smooth.  The chain rule
(`IsScSmooth.comp`) then gives, for a family `cut` of cut-offs whose coordinates are sc-smooth
jointly in `p = (R, ϑ)`:

* **`saQJVB_dL_isScSmooth`**: `(p, v, v̂, g) ↦ DL_p(v) v̂ · g` is sc-smooth on
  `ℝ² ⊕ ((blocks ⊕ blocks) ⊕ (H^{2+m,δ_m})^{n ⊕ n})`, with level-`m` map
  `saQJV_dL … m k (cut p · m)` (`saQJVB_levelMap_dL`);
* `saQJVB_L_isScSmooth`, `saQJVB_P_isScSmooth`: the same for `(p, v, g) ↦ L_p(v) g` and for
  `(p, v) ↦ P_p(v)`, with level maps `saQJV_L`, `saQJV_P` (`saQJVB_levelMap_L`,
  `saQJVB_levelMap_P`).

With the `x` and the `y` cut-off gluings this holds on both halves (`saQJVB_jointX`,
`saQJVB_jointY`).  The gluing parameter `a ∈ ℂ`, `a ≠ 0`, enters through
`R(a) = e^{1/|a|} - e` and the twist `ϑ(a) = -arg(a)/2π` (`glLength`, `glTwist`).  The twist is
smooth only up to integers (`saQJVB_twist_lift`), and the cut-off gluings depend on `ϑ` only
modulo `1` (`saQJVB_cutXF_int`, `saQJVB_cutYF_int`); so the maps in `a` are sc-smooth on
`{a ≠ 0} ⊕ …` (`IsScSmooth.of_locally`):

* **`saQJVA_prop412_two_joint`**: for every section atlas, `(a, u, û, η) ↦ DL_a(u) û · η` is
  sc-smooth on `{a ≠ 0} ⊕ ((blocks ⊕ blocks) ⊕ (H^{2+m,δ_m})^{n ⊕ n})`, and on level `m` it is
  `saQJV_dL … m k (saQJV_cutX … m A (R(a)) (ϑ(a)))`, on the `x` half and on the `y` half; the
  same holds for `(a, u, η) ↦ L_a(u) η` and `(a, u) ↦ P_a(u)`.

No hypotheses are added: `J`, `q`, the atlas and the level structure are those of
`saQJV_prop412_two_partial`, so the nonzero section of `saQJV_C1_witness` applies.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (Zs famMap δ_nonneg reflH isCutoff_stdCutoff glLength glTwist expProfile)

noncomputable section

namespace GWMemoir

/-! ## 1. Projections of the domain -/

section Proj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The domain `W ⊕ ((blocks ⊕ blocks) ⊕ (H^{2+m,δ_m})^{n ⊕ n})` of `DL`, for a parameter space
`W`. -/
abbrev saQJVB_DD (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ScBanach :=
  (ScBanach.const W).prod
    (((blocks A δ h0 hmono).prod (blocks A δ h0 hmono)).prod (saQJVB_GS δ h0 hmono E))

/-- The domain `W ⊕ (blocks ⊕ (H^{2+m,δ_m})^{n ⊕ n})` of `L`. -/
abbrev saQJVB_DL (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ScBanach :=
  (ScBanach.const W).prod ((blocks A δ h0 hmono).prod (saQJVB_GS δ h0 hmono E))

/-- `(p, ((v, w), g)) ↦ (p, v)`. -/
def saQJVB_pr1 : ScOperator (saQJVB_DD δ h0 hmono (A := A) W)
    ((ScBanach.const W).prod (blocks A δ h0 hmono)) where
  lvl _ := (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  incl_comm _ _ := rfl

/-- `(p, ((v, w), g)) ↦ (p, w)`. -/
def saQJVB_pr2 : ScOperator (saQJVB_DD δ h0 hmono (A := A) W)
    ((ScBanach.const W).prod (blocks A δ h0 hmono)) where
  lvl _ := (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  incl_comm _ _ := rfl

/-- `(p, ((v, w), g)) ↦ g`. -/
def saQJVB_pr3 : ScOperator (saQJVB_DD δ h0 hmono (A := A) W) (saQJVB_GS δ h0 hmono E) where
  lvl _ := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  incl_comm _ _ := rfl

/-- `(p, (v, g)) ↦ (p, v)`. -/
def saQJVB_prL1 : ScOperator (saQJVB_DL δ h0 hmono (A := A) W)
    ((ScBanach.const W).prod (blocks A δ h0 hmono)) where
  lvl _ := (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  incl_comm _ _ := rfl

/-- `(p, (v, g)) ↦ g`. -/
def saQJVB_prL2 : ScOperator (saQJVB_DL δ h0 hmono (A := A) W) (saQJVB_GS δ h0 hmono E) where
  lvl _ := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  incl_comm _ _ := rfl

end Proj

/-! ## 2. The chain rule in `p = (R, ϑ)` -/

section Chain

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
  (cutF : ℝ × ℝ → Fin (Module.finrank ℝ E) → ScOperator (blocks A δ h0 hmono)
    (Zs δ h0 hmono 3))

/-- **`(p, v, v̂, g) ↦ DL_p(v) v̂ · g`** on level `0`. -/
def saQJVB_dLmap (x : (saQJVB_DD δ h0 hmono (A := A) (ℝ × ℝ)) 0) : (Zs δ h0 hmono 2) 0 :=
  saQJV_dL J q δ h0 hmono 0 k (fun l => cutF x.1 l 0) x.2.1.1 x.2.1.2 x.2.2

/-- **`(p, v, g) ↦ L_p(v) g`** on level `0`. -/
def saQJVB_Lmap (x : (saQJVB_DL δ h0 hmono (A := A) (ℝ × ℝ)) 0) : (Zs δ h0 hmono 2) 0 :=
  saQJV_L J q δ h0 hmono 0 k (fun l => cutF x.1 l 0) x.2.1 x.2.2

/-- **`(p, v) ↦ P_p(v)`** on level `0`. -/
def saQJVB_Pmap (x : (saQJVB_PB δ h0 hmono (A := A)) 0) : (Zs δ h0 hmono 2) 0 :=
  saQJV_P J q δ h0 hmono 0 k (fun l => cutF x.1 l 0) x.2

variable {cutF}
variable (hcut : ∀ l, IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
  (famMap fun p => cutF p l))

include hcut in
/-- **The chain rule: `(p, v, v̂, g) ↦ DL_p(v) v̂ · g` is sc-smooth** on
`ℝ² ⊕ ((blocks ⊕ blocks) ⊕ (H^{2+m,δ_m})^{n ⊕ n})`. -/
theorem saQJVB_dL_isScSmooth :
    IsScSmooth (univ : Set ((saQJVB_DD δ h0 hmono (A := A) (ℝ × ℝ)) 0))
      (saQJVB_dLmap J q δ h0 hmono k cutF) := by
  have hT := saQJVB_T_isScSmooth_of cutF hcut
  have hU := isScDomain_univ (saQJVB_DD δ h0 hmono (A := A) (ℝ × ℝ))
  have h1 := IsScSmooth.comp hU (isScDomain_univ _) hT
    ((saQJVB_pr1 δ h0 hmono).isScSmooth hU) (mapsTo_univ _ _)
  have h2 := IsScSmooth.comp hU (isScDomain_univ _) hT
    ((saQJVB_pr2 δ h0 hmono).isScSmooth hU) (mapsTo_univ _ _)
  have h3 := (saQJVB_pr3 δ h0 hmono (A := A) (W := ℝ × ℝ)).isScSmooth hU
  have h := IsScSmooth.comp hU (isScDomain_univ _) (saQJVB_dM_isScSmooth J q δ h0 hmono k)
    ((h1.scPair hU h2).scPair hU h3) (mapsTo_univ _ _)
  exact IsScSmooth.congr hU (fun _ _ => rfl) h

include hcut in
/-- `(p, v, g) ↦ L_p(v) g` is sc-smooth on `ℝ² ⊕ (blocks ⊕ (H^{2+m,δ_m})^{n ⊕ n})`. -/
theorem saQJVB_L_isScSmooth :
    IsScSmooth (univ : Set ((saQJVB_DL δ h0 hmono (A := A) (ℝ × ℝ)) 0))
      (saQJVB_Lmap J q δ h0 hmono k cutF) := by
  have hT := saQJVB_T_isScSmooth_of cutF hcut
  have hU := isScDomain_univ (saQJVB_DL δ h0 hmono (A := A) (ℝ × ℝ))
  have h1 := IsScSmooth.comp hU (isScDomain_univ _) hT
    ((saQJVB_prL1 δ h0 hmono).isScSmooth hU) (mapsTo_univ _ _)
  have h2 := (saQJVB_prL2 δ h0 hmono (A := A) (W := ℝ × ℝ)).isScSmooth hU
  have h := IsScSmooth.comp hU (isScDomain_univ _) (saQJVB_M_isScSmooth J q δ h0 hmono k)
    (h1.scPair hU h2) (mapsTo_univ _ _)
  exact IsScSmooth.congr hU (fun _ _ => rfl) h

include hcut in
/-- `(p, v) ↦ P_p(v) = L_p(v)(D_p v)` is sc-smooth on `ℝ² ⊕ blocks`. -/
theorem saQJVB_P_isScSmooth :
    IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
      (saQJVB_Pmap J q δ h0 hmono k cutF) := by
  have hT := saQJVB_T_isScSmooth_of cutF hcut
  have hD := saQJVB_D_isScSmooth_of cutF hcut
  have hU := isScDomain_univ (saQJVB_PB δ h0 hmono (A := A))
  have h := IsScSmooth.comp hU (isScDomain_univ _) (saQJVB_M_isScSmooth J q δ h0 hmono k)
    (hT.scPair hU hD) (mapsTo_univ _ _)
  exact IsScSmooth.congr hU (fun _ _ => rfl) h

omit hcut

lemma saQJVB_DD_toBase {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (m : ℕ) (x : (saQJVB_DD δ h0 hmono (A := A) W) m) :
    (saQJVB_DD δ h0 hmono (A := A) W).toBase m x =
      ((x.1, (((blocks A δ h0 hmono).toBase m x.2.1.1, (blocks A δ h0 hmono).toBase m x.2.1.2),
        (saQJVB_GS δ h0 hmono E).toBase m x.2.2)) : (saQJVB_DD δ h0 hmono (A := A) W) 0) := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase, ScBanach.prod_toBase,
    ScBanach.prod_toBase]

lemma saQJVB_DL_toBase {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (m : ℕ) (x : (saQJVB_DL δ h0 hmono (A := A) W) m) :
    (saQJVB_DL δ h0 hmono (A := A) W).toBase m x =
      ((x.1, ((blocks A δ h0 hmono).toBase m x.2.1, (saQJVB_GS δ h0 hmono E).toBase m x.2.2)) :
        (saQJVB_DL δ h0 hmono (A := A) W) 0) := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase, ScBanach.prod_toBase]

lemma saQJVB_PB_toBase (m : ℕ) (x : (saQJVB_PB δ h0 hmono (A := A)) m) :
    (saQJVB_PB δ h0 hmono (A := A)).toBase m x =
      ((x.1, (blocks A δ h0 hmono).toBase m x.2) : (saQJVB_PB δ h0 hmono (A := A)) 0) := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]

variable (cutF)

/-- **On level `m`, the map `(p, v, v̂, g) ↦ DL_p(v) v̂ · g` is `saQJV_dL … m`.** -/
theorem saQJVB_levelMap_dL (m : ℕ) (x : (saQJVB_DD δ h0 hmono (A := A) (ℝ × ℝ)) m) :
    levelMap (saQJVB_dLmap J q δ h0 hmono k cutF) m x =
      saQJV_dL J q δ h0 hmono m k (fun l => cutF x.1 l m) x.2.1.1 x.2.1.2 x.2.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [saQJVB_DD_toBase]
  change (Zs δ h0 hmono 2).toBase m (saQJV_dM J q δ h0 hmono m k
      (saQJVB_TSc δ h0 hmono (cutF x.1) m x.2.1.1) (saQJVB_TSc δ h0 hmono (cutF x.1) m x.2.1.2)
      x.2.2) = saQJV_dM J q δ h0 hmono 0 k
      (saQJVB_TSc δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2.1.1))
      (saQJVB_TSc δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2.1.2))
      ((saQJVB_GS δ h0 hmono E).toBase m x.2.2)
  rw [saQJVB_dM_toBase, ScOperator.toBase_comm, ScOperator.toBase_comm]

/-- On level `m`, the map `(p, v, g) ↦ L_p(v) g` is `saQJV_L … m`. -/
theorem saQJVB_levelMap_L (m : ℕ) (x : (saQJVB_DL δ h0 hmono (A := A) (ℝ × ℝ)) m) :
    levelMap (saQJVB_Lmap J q δ h0 hmono k cutF) m x =
      saQJV_L J q δ h0 hmono m k (fun l => cutF x.1 l m) x.2.1 x.2.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [saQJVB_DL_toBase]
  change (Zs δ h0 hmono 2).toBase m (saQJV_M J q δ h0 hmono m k
      (saQJVB_TSc δ h0 hmono (cutF x.1) m x.2.1) x.2.2) = saQJV_M J q δ h0 hmono 0 k
      (saQJVB_TSc δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2.1))
      ((saQJVB_GS δ h0 hmono E).toBase m x.2.2)
  rw [saQJVB_M_toBase, ScOperator.toBase_comm]

/-- On level `m`, the map `(p, v) ↦ P_p(v)` is `saQJV_P … m`. -/
theorem saQJVB_levelMap_P (m : ℕ) (x : (saQJVB_PB δ h0 hmono (A := A)) m) :
    levelMap (saQJVB_Pmap J q δ h0 hmono k cutF) m x =
      saQJV_P J q δ h0 hmono m k (fun l => cutF x.1 l m) x.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [saQJVB_PB_toBase]
  change (Zs δ h0 hmono 2).toBase m (saQJV_M J q δ h0 hmono m k
      (saQJVB_TSc δ h0 hmono (cutF x.1) m x.2) (saQJVB_DSc δ h0 hmono (cutF x.1) m x.2)) =
    saQJV_M J q δ h0 hmono 0 k
      (saQJVB_TSc δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2))
      (saQJVB_DSc δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2))
  rw [saQJVB_M_toBase, ScOperator.toBase_comm, ScOperator.toBase_comm]

end Chain

/-! ## 3. The two halves, for every `(R, ϑ) ∈ ℝ²` -/

section Halves

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

/-- **Prop 4.12 (2) on the `x` half, jointly in `(R, ϑ)`**: `(R, ϑ, v, v̂, g) ↦ DL_a(v) v̂ · g`,
`(R, ϑ, v, g) ↦ L_a(v) g` and `(R, ϑ, v) ↦ P_a(v)` are sc-smooth, and on level `m` they are the
maps `saQJV_dL`, `saQJV_L`, `saQJV_P` of `SaQFredJVC1N.lean` with the cut-off
`saQJV_cutX … m A R ϑ`. -/
theorem saQJVB_jointX :
    (IsScSmooth (univ : Set ((saQJVB_DD δ h0 hmono (A := A) (ℝ × ℝ)) 0))
        (saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A)) ∧
      ∀ m (x : (saQJVB_DD δ h0 hmono (A := A) (ℝ × ℝ)) m),
        levelMap (saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A)) m x =
          saQJV_dL J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A x.1.1 x.1.2) x.2.1.1 x.2.1.2
            x.2.2) ∧
    (IsScSmooth (univ : Set ((saQJVB_DL δ h0 hmono (A := A) (ℝ × ℝ)) 0))
        (saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A)) ∧
      ∀ m (x : (saQJVB_DL δ h0 hmono (A := A) (ℝ × ℝ)) m),
        levelMap (saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A)) m x =
          saQJV_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A x.1.1 x.1.2) x.2.1 x.2.2) ∧
    (IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
        (saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A)) ∧
      ∀ m (x : (saQJVB_PB δ h0 hmono (A := A)) m),
        levelMap (saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A)) m x =
          saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A x.1.1 x.1.2) x.2) := by
  have hc : ∀ l, IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
      (famMap fun p => saQJVB_cutXF δ h0 hmono A p l) := fun l =>
    saQJVB_cutX_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l
  exact ⟨⟨saQJVB_dL_isScSmooth J q δ h0 hmono k hc, saQJVB_levelMap_dL J q δ h0 hmono k _⟩,
    ⟨saQJVB_L_isScSmooth J q δ h0 hmono k hc, saQJVB_levelMap_L J q δ h0 hmono k _⟩,
    ⟨saQJVB_P_isScSmooth J q δ h0 hmono k hc, saQJVB_levelMap_P J q δ h0 hmono k _⟩⟩

/-- **Prop 4.12 (2) on the `y` half, jointly in `(R, ϑ)`.** -/
theorem saQJVB_jointY :
    (IsScSmooth (univ : Set ((saQJVB_DD δ h0 hmono (A := A) (ℝ × ℝ)) 0))
        (saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A)) ∧
      ∀ m (x : (saQJVB_DD δ h0 hmono (A := A) (ℝ × ℝ)) m),
        levelMap (saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A)) m x =
          saQJV_dL J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A x.1.1 x.1.2) x.2.1.1 x.2.1.2
            x.2.2) ∧
    (IsScSmooth (univ : Set ((saQJVB_DL δ h0 hmono (A := A) (ℝ × ℝ)) 0))
        (saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A)) ∧
      ∀ m (x : (saQJVB_DL δ h0 hmono (A := A) (ℝ × ℝ)) m),
        levelMap (saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A)) m x =
          saQJV_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A x.1.1 x.1.2) x.2.1 x.2.2) ∧
    (IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
        (saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A)) ∧
      ∀ m (x : (saQJVB_PB δ h0 hmono (A := A)) m),
        levelMap (saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A)) m x =
          saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A x.1.1 x.1.2) x.2) := by
  have hc : ∀ l, IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
      (famMap fun p => saQJVB_cutYF δ h0 hmono A p l) := fun l =>
    saQJVB_cutY_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l
  exact ⟨⟨saQJVB_dL_isScSmooth J q δ h0 hmono k hc, saQJVB_levelMap_dL J q δ h0 hmono k _⟩,
    ⟨saQJVB_L_isScSmooth J q δ h0 hmono k hc, saQJVB_levelMap_L J q δ h0 hmono k _⟩,
    ⟨saQJVB_P_isScSmooth J q δ h0 hmono k hc, saQJVB_levelMap_P J q δ h0 hmono k _⟩⟩

end Halves

/-! ## 4. The gluing parameter `a ∈ ℂ`, `a ≠ 0` -/

section Param

/-- `R(a) = e^{1/|a|} - e` is `C^∞` at every `a ≠ 0`. -/
lemma saQJVB_contDiffAt_len {a : ℂ} (ha : a ≠ 0) : ContDiffAt ℝ ∞ glLength a := by
  change ContDiffAt ℝ ∞ (fun a : ℂ => Real.exp ‖a‖⁻¹ - Real.exp 1) a
  exact (Real.contDiff_exp.contDiffAt.comp a
    ((contDiffAt_norm ℝ ha).inv (norm_ne_zero_iff.2 ha))).sub contDiffAt_const

/-- `arg` is `C^∞` on the slit plane. -/
lemma saQJVB_contDiffAt_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg z := by
  have e : Complex.arg = fun z => Complex.imCLM (Complex.log z) :=
    funext fun z => (Complex.log_im z).symm
  rw [e]
  exact Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hz).restrict_scalars ℝ)

/-- **Near every `a₀ ≠ 0` the twist `ϑ(a) = -arg(a)/2π` agrees, up to integers, with a `C^∞`
function.** -/
lemma saQJVB_twist_lift {a₀ : ℂ} (h : a₀ ≠ 0) :
    ∃ (θ : ℂ → ℝ) (V : Set ℂ), IsOpen V ∧ a₀ ∈ V ∧ ContDiffOn ℝ ∞ θ V ∧
      ∀ a ∈ V, a ≠ 0 → ∃ j : ℤ, glTwist a = θ a + j := by
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane h with hs | hs
  · refine ⟨glTwist, Complex.slitPlane, Complex.isOpen_slitPlane, hs, fun z hz => ?_,
      fun a _ _ => ⟨0, by simp⟩⟩
    change ContDiffWithinAt ℝ ∞ (fun a : ℂ => -Complex.arg a / (2 * Real.pi)) _ z
    exact (((saQJVB_contDiffAt_arg hz).neg).div_const _).contDiffWithinAt
  · refine ⟨fun a => -Complex.arg (-a) / (2 * Real.pi) + 1 / 2, (fun a => -a) ⁻¹' Complex.slitPlane,
      Complex.isOpen_slitPlane.preimage continuous_neg, hs, fun z hz => ?_, fun a _ ha => ?_⟩
    · have h1 : ContDiffAt ℝ ∞ (fun a : ℂ => Complex.arg (-a)) z :=
        (saQJVB_contDiffAt_arg hz).comp z contDiff_neg.contDiffAt
      exact ((h1.neg.div_const _).add contDiffAt_const).contDiffWithinAt
    · have e := Complex.arg_neg_coe_angle ha
      rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
      obtain ⟨j, hj⟩ := e
      refine ⟨j, ?_⟩
      have hpi := Real.pi_pos
      simp only [glTwist]
      field_simp
      linarith

variable {X Y : ScBanach}

/-- The parameter map `(a, y) ↦ ((R(a), ϑ(a)), y)`. -/
def saQJVB_par (x : ((ScBanach.const ℂ).prod X) 0) : ((ScBanach.const (ℝ × ℝ)).prod X) 0 :=
  ((glLength x.1, glTwist x.1), x.2)

/-- **The gluing parameter**: if `G` is sc-smooth on `ℝ² ⊕ X` and depends on `ϑ` only modulo
`1`, then `(a, y) ↦ G(R(a), ϑ(a), y)` is sc-smooth on `{a ≠ 0} ⊕ X`. -/
theorem saQJVB_param_isScSmooth {G : ((ScBanach.const (ℝ × ℝ)).prod X) 0 → Y 0}
    (hG : IsScSmooth univ G) (hper : ∀ (R ϑ : ℝ) (j : ℤ) (y : X 0),
      G ((R, ϑ + j), y) = G ((R, ϑ), y)) :
    IsScSmooth {x : ((ScBanach.const ℂ).prod X) 0 | x.1 ≠ 0} (G ∘ saQJVB_par) := by
  have hUo : IsOpen {x : ((ScBanach.const ℂ).prod X) 0 | x.1 ≠ 0} :=
    isOpen_ne.preimage continuous_fst
  have hU : IsScDomain ((ScBanach.const ℂ).prod X) {x | x.1 ≠ 0} := by
    have := (isScDomain_univ ((ScBanach.const ℂ).prod X)).inter_isOpen hUo
    rwa [univ_inter] at this
  refine IsScSmooth.of_locally hU fun x hx => ?_
  obtain ⟨θ, V, hVo, hxV, hθ, hθk⟩ := saQJVB_twist_lift hx
  have hWo : IsOpen (Prod.fst ⁻¹' V : Set (((ScBanach.const ℂ).prod X) 0)) :=
    hVo.preimage continuous_fst
  refine ⟨Prod.fst ⁻¹' V, hWo, hxV, ?_⟩
  have hUW := hU.inter_isOpen hWo
  have h1 : IsScSmooth (F := ScBanach.const (ℝ × ℝ))
      ({x : ((ScBanach.const ℂ).prod X) 0 | x.1 ≠ 0} ∩ Prod.fst ⁻¹' V)
      (fun x => ((glLength x.1, θ x.1) : ℝ × ℝ)) := by
    refine IsScSmooth.of_contDiffOn_finiteDimensional hUW fun y hy => ?_
    exact (((saQJVB_contDiffAt_len hy.1).comp y contDiffAt_fst).prodMk
      ((hθ.contDiffAt (hVo.mem_nhds hy.2)).comp y contDiffAt_fst)).contDiffWithinAt
  have h2 := (ScBanach.prodSndOp (ScBanach.const ℂ) X).isScSmooth hUW
  have h := IsScSmooth.comp hUW (isScDomain_univ _) hG (h1.scPair hUW h2) (mapsTo_univ _ _)
  refine IsScSmooth.congr hUW (fun y hy => ?_) h
  obtain ⟨j, hj⟩ := hθk y.1 hy.2 hy.1
  change G ((glLength y.1, θ y.1), y.2) = G ((glLength y.1, glTwist y.1), y.2)
  rw [hj, hper]

/-- The level maps of `(a, y) ↦ G(R(a), ϑ(a), y)` are those of `G` at `(R(a), ϑ(a))`. -/
theorem saQJVB_levelMap_par (G : ((ScBanach.const (ℝ × ℝ)).prod X) 0 → Y 0) (m : ℕ)
    (x : ((ScBanach.const ℂ).prod X) m) :
    levelMap (G ∘ saQJVB_par) m x =
      levelMap G m (((glLength x.1, glTwist x.1), x.2) : ((ScBanach.const (ℝ × ℝ)).prod X) m) := by
  unfold levelMap
  rw [ScBanach.prod_toBase, ScBanach.const_toBase, ScBanach.prod_toBase, ScBanach.const_toBase]
  rfl

end Param

/-! ## 5. Prop 4.12 (2) jointly in the gluing parameter -/

section Main

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

lemma saQJVB_reflSc_int (R ϑ : ℝ) (j : ℤ) :
    saQJVA_reflSc 3 δ h0 hmono (R, ϑ + j) = saQJVA_reflSc 3 δ h0 hmono (R, ϑ) :=
  ScOperator.ext_base (ContinuousLinearMap.ext fun u => Neck.reflH_int R ϑ j u)

/-- The `x` cut-off gluing depends on the twist only modulo `1`. -/
lemma saQJVB_cutXF_int (R ϑ : ℝ) (j : ℤ) :
    saQJVB_cutXF δ h0 hmono A (R, ϑ + j) = saQJVB_cutXF δ h0 hmono A (R, ϑ) := by
  funext l
  simp only [saQJVB_cutXF, saQJVB_cutXSc, saQJVB_glueWSc, saQJVB_reflSc_int]

/-- The `y` cut-off gluing depends on the twist only modulo `1`. -/
lemma saQJVB_cutYF_int (R ϑ : ℝ) (j : ℤ) :
    saQJVB_cutYF δ h0 hmono A (R, ϑ + j) = saQJVB_cutYF δ h0 hmono A (R, ϑ) := by
  funext l
  simp only [saQJVB_cutYF, saQJVB_cutYSc, saQJVB_glueWSc, saQJVB_reflSc_int]

/-- **Prop 4.12 (2) for `P`, jointly in the gluing parameter, on both halves**: for every
section atlas, the map `(a, u, û, η) ↦ DL_a(u) û · η` is sc-smooth on
`{a ≠ 0} ⊕ ((blocks ⊕ blocks) ⊕ (H^{2+m,δ_m})^{n ⊕ n})`, `a ∈ ℂ`, and on level `m` it is
`saQJV_dL … m k (saQJV_cutX … m A (R(a)) (ϑ(a)))`, the derivative `DL_a` of
`saQJV_prop412_two_partial` at `(R(a), ϑ(a))`; the same with `saQJV_cutY` on the `y` half. -/
theorem saQJVA_prop412_two_joint :
    (IsScSmooth {x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0 | x.1 ≠ 0}
        (saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) ∧
      ∀ m (x : (saQJVB_DD δ h0 hmono (A := A) ℂ) m),
        levelMap (saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) m x =
          saQJV_dL J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A (glLength x.1) (glTwist x.1))
            x.2.1.1 x.2.1.2 x.2.2) ∧
    (IsScSmooth {x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0 | x.1 ≠ 0}
        (saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) ∧
      ∀ m (x : (saQJVB_DD δ h0 hmono (A := A) ℂ) m),
        levelMap (saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) m x =
          saQJV_dL J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A (glLength x.1) (glTwist x.1))
            x.2.1.1 x.2.1.2 x.2.2) := by
  refine ⟨⟨saQJVB_param_isScSmooth (saQJVB_jointX J q δ h0 hmono k A).1.1 fun R ϑ j y => ?_,
      fun m x => (saQJVB_levelMap_par _ m x).trans (saQJVB_levelMap_dL J q δ h0 hmono k _ m _)⟩,
    ⟨saQJVB_param_isScSmooth (saQJVB_jointY J q δ h0 hmono k A).1.1 fun R ϑ j y => ?_,
      fun m x => (saQJVB_levelMap_par _ m x).trans (saQJVB_levelMap_dL J q δ h0 hmono k _ m _)⟩⟩
  · simp only [saQJVB_dLmap]
    rw [saQJVB_cutXF_int]
  · simp only [saQJVB_dLmap]
    rw [saQJVB_cutYF_int]

/-- **Prop 4.12 (2) for `L_a` and `P_a` jointly in the gluing parameter, on both halves**:
`(a, u, η) ↦ L_a(u) η` and `(a, u) ↦ P_a(u) = P(⊕_a u)` are sc-smooth on `{a ≠ 0} ⊕ …`, with
level-`m` maps `saQJV_L`, `saQJV_P` at `(R(a), ϑ(a))`. -/
theorem saQJVB_prop412_LP_joint :
    (IsScSmooth {x : (saQJVB_DL δ h0 hmono (A := A) ℂ) 0 | x.1 ≠ 0}
        (saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) ∧
      ∀ m (x : (saQJVB_DL δ h0 hmono (A := A) ℂ) m),
        levelMap (saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) m x =
          saQJV_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A (glLength x.1) (glTwist x.1))
            x.2.1 x.2.2) ∧
    (IsScSmooth {x : (saQJVB_DL δ h0 hmono (A := A) ℂ) 0 | x.1 ≠ 0}
        (saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) ∧
      ∀ m (x : (saQJVB_DL δ h0 hmono (A := A) ℂ) m),
        levelMap (saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) m x =
          saQJV_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A (glLength x.1) (glTwist x.1))
            x.2.1 x.2.2) ∧
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0 | x.1 ≠ 0}
        (saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m),
        levelMap (saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) m x =
          saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A (glLength x.1) (glTwist x.1))
            x.2) ∧
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0 | x.1 ≠ 0}
        (saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m),
        levelMap (saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) m x =
          saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A (glLength x.1) (glTwist x.1))
            x.2) := by
  refine ⟨⟨saQJVB_param_isScSmooth (saQJVB_jointX J q δ h0 hmono k A).2.1.1 fun R ϑ j y => ?_,
      fun m x => (saQJVB_levelMap_par _ m x).trans (saQJVB_levelMap_L J q δ h0 hmono k _ m _)⟩,
    ⟨saQJVB_param_isScSmooth (saQJVB_jointY J q δ h0 hmono k A).2.1.1 fun R ϑ j y => ?_,
      fun m x => (saQJVB_levelMap_par _ m x).trans (saQJVB_levelMap_L J q δ h0 hmono k _ m _)⟩,
    ⟨saQJVB_param_isScSmooth (saQJVB_jointX J q δ h0 hmono k A).2.2.1 fun R ϑ j y => ?_,
      fun m x => (saQJVB_levelMap_par _ m x).trans (saQJVB_levelMap_P J q δ h0 hmono k _ m _)⟩,
    ⟨saQJVB_param_isScSmooth (saQJVB_jointY J q δ h0 hmono k A).2.2.1 fun R ϑ j y => ?_,
      fun m x => (saQJVB_levelMap_par _ m x).trans (saQJVB_levelMap_P J q δ h0 hmono k _ m _)⟩⟩
  · simp only [saQJVB_Lmap]
    rw [saQJVB_cutXF_int]
  · simp only [saQJVB_Lmap]
    rw [saQJVB_cutYF_int]
  · simp only [saQJVB_Pmap]
    rw [saQJVB_cutXF_int]
  · simp only [saQJVB_Pmap]
    rw [saQJVB_cutYF_int]

end Main

end GWMemoir
