import GWMemoir.SaQFredJVGSec

/-!
# The pair maps with the `y` half built from the asymptotic constant at the node `y`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the maps `Â(a, u, η)`
(p. 106) and `B̂(a, u, û, η)` (p. 168), Prop 4.12 (pp. 107, 165–170).

At `a = 0` the memoir's `Â(0, u, η)` is `(A(u⁺) η⁺, A(u⁻) η⁻)`, with `u^± = c + r^±` and `c` the
common asymptotic constant (p. 166).  The map `T = (c, r)` of `saQJV_T` takes `c` at the node `x`
on both halves; on sections the constants at `x` and `y` agree (`sa_const_eq`), so the `y` half
is read at `y` there (`saQJVD_T_neckY_sec`), but on the full block scale it is not.  Here the
`y` half is built from the constant at `y`:

* `saQJVG_TY`: `T^y(v) = (c_y(v), r(v))`; with the neck blocks at `y` it is the representative
  `u⁻ = (c_y, r_y)` (`saQJVG_TY_neckY`), and on sections it is `T` (`saQJVG_TY_sec`).
* `saQJVG_LYmap`, `saQJVG_L1Ymap`, `saQJVG_PYmap`, `saQJVG_dLYmap`: `L`, `L¹`, `P` and `DL`
  built from `T^y`; each is sc-smooth jointly in the gluing parameter, with explicit level maps
  (`saQJVG_LY_isScSmooth`, …).
* **`saQJVG_pairLY_disk`**, **`saQJVG_pairL1Y_disk`**, **`saQJVG_pairPY_disk`**,
  **`saQJVG_pairDLY_disk`**: the pair maps, `x` half as before and `y` half from `T^y`, are
  sc-smooth on the disk `{|a| < 1/2}`, and at `a = 0` their level maps are
  `(A(u⁺) η⁺, A(u⁻) η⁻)`, `(P(u⁺), P(u⁻))` and `([DA(u⁺) û⁺] η⁺, [DA(u⁻) û⁻] η⁻)` for **all**
  blocks, not only for sections.
* **`saQJVG_pairLY_sec_eq`**, …, **`saQJVG_pairDLY_sec_eq`**: on the section scale the new pair
  maps are the pair maps of `SaQFredJVFPair.lean` and `SaQFredJVDPair.lean`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (Zs famMap famDom isScDomain_famDom glLength glTwist isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. `T^y = (c_y, r)` -/

section TY

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}

/-- **`T^y(v) = (c_y(v), r(v))`**: the asymptotic constant at the node `y` and a cut-off gluing
`cut` of the level-`m` blocks. -/
def saQJVG_TY
    (cut : Fin (Module.finrank ℝ E) → (blocks A δ h0 hmono) m →L[ℝ] saQJV_H δ h0 hmono m 3) :
    (blocks A δ h0 hmono) m →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) ×
      (Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 3) :=
  (ContinuousLinearMap.pi fun l => neckCL δ h0 hmono m (glNodeY A, l)).prod
    (ContinuousLinearMap.pi cut)

/-- With the neck blocks at `y`, `T^y` is the representative `u⁻ = (c_y, r_y)` at `y`. -/
lemma saQJVG_TY_neckY :
    saQJVG_TY δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) =
      saQJVD_Tnode δ h0 hmono m (glNodeY A) := rfl

/-- **On sections `T^y = T`**, for every cut-off gluing: the constants at the two nodes agree. -/
lemma saQJVG_TY_sec
    (cut : Fin (Module.finrank ℝ E) → (blocks A δ h0 hmono) m →L[ℝ] saQJV_H δ h0 hmono m 3)
    {v : (blocks A δ h0 hmono) m}
    (hv : (blocks A δ h0 hmono).toBase m v ∈ sectionSpace A δ h0 hmono) :
    saQJVG_TY δ h0 hmono m cut v = saQJV_T δ h0 hmono m cut v :=
  Prod.ext (funext fun l => saQJVD_neckCL_sec δ h0 hmono m hv l) rfl

/-- The asymptotic constants `c_y(v)` as an sc-operator `blocks → ℝⁿ`. -/
def saQJVG_constScY :
    ScOperator (blocks A δ h0 hmono) (ScBanach.const (Fin (Module.finrank ℝ E) → ℝ)) where
  lvl m := ContinuousLinearMap.pi fun l => neckCL δ h0 hmono m (glNodeY A, l)
  incl_comm _ _ := rfl

variable (cut : Fin (Module.finrank ℝ E) → ScOperator (blocks A δ h0 hmono) (Zs δ h0 hmono 3))

/-- **`T^y = (c_y, r)`** as an sc-operator, for a family of sc-operators `r = (cut_l)_l`. -/
def saQJVG_TScY : ScOperator (blocks A δ h0 hmono) (saQJVB_TS δ h0 hmono E) where
  lvl m := saQJVG_TY δ h0 hmono m (fun l => cut l m)
  incl_comm m v := Prod.ext rfl (funext fun l => (cut l).incl_comm m v)

end TY

/-! ## 2. `L`, `L¹`, `P` and `DL` built from `T^y`, jointly in `a` -/

section Chain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
  (cutF : ℂ → Fin (Module.finrank ℝ E) → ScOperator (blocks A δ h0 hmono) (Zs δ h0 hmono 3))

/-- `(a, v, g) ↦ M(T^y_a v) g` on level `0`. -/
def saQJVG_LYmap (x : (saQJVB_DL δ h0 hmono (A := A) ℂ) 0) : (Zs δ h0 hmono 2) 0 :=
  saQJV_M J q δ h0 hmono 0 k (saQJVG_TY δ h0 hmono 0 (fun l => cutF x.1 l 0) x.2.1) x.2.2

/-- `(a, v, g) ↦ M¹(T^y_a v) g` on level `0`, `g ∈ F¹`. -/
def saQJVG_L1Ymap (x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) 0) : (Zs δ h0 hmono 2).shift 0 :=
  saQJVE_M1 J q δ h0 hmono 0 k (saQJVG_TY δ h0 hmono 0 (fun l => cutF x.1 l 0) x.2.1) x.2.2

/-- `(a, v) ↦ M(T^y_a v)(D_a v)` on level `0`. -/
def saQJVG_PYmap (x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0) : (Zs δ h0 hmono 2) 0 :=
  saQJV_M J q δ h0 hmono 0 k (saQJVG_TY δ h0 hmono 0 (fun l => cutF x.1 l 0) x.2)
    (saQJV_D δ h0 hmono 0 (fun l => cutF x.1 l 0) x.2)

/-- `(a, v, v̂, g) ↦ DM(T^y_a v)(T^y_a v̂) g` on level `0`. -/
def saQJVG_dLYmap (x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0) : (Zs δ h0 hmono 2) 0 :=
  saQJV_dM J q δ h0 hmono 0 k (saQJVG_TY δ h0 hmono 0 (fun l => cutF x.1 l 0) x.2.1.1)
    (saQJVG_TY δ h0 hmono 0 (fun l => cutF x.1 l 0) x.2.1.2) x.2.2

variable {B : Set ℂ} {cutF}

/-- `(a, v) ↦ T^y_a v` is sc-smooth on `B ⊕ blocks` when each coordinate of the cut-offs is. -/
theorem saQJVG_TY_isScSmooth (hB : IsOpen B)
    (h : ∀ l, IsScSmooth (famDom (blocks A δ h0 hmono) B) (famMap fun p => cutF p l)) :
    IsScSmooth (famDom (blocks A δ h0 hmono) B)
      (famMap fun p => saQJVG_TScY δ h0 hmono (cutF p)) := by
  have hU := isScDomain_famDom (X := blocks A δ h0 hmono) hB
  have hc : IsScSmooth (famDom (blocks A δ h0 hmono) B)
      (fun x => saQJVG_constScY δ h0 hmono (A := A) 0 x.2) :=
    IsScSmooth.comp hU (isScDomain_univ _)
      ((saQJVG_constScY δ h0 hmono).isScSmooth (isScDomain_univ _))
      ((ScBanach.prodSndOp _ _).isScSmooth hU) (mapsTo_univ _ _)
  have hr := saQJVB_isScSmooth_pi (F := fun _ : Fin (Module.finrank ℝ E) => Zs δ h0 hmono 3)
    hU h
  exact IsScSmooth.congr hU (fun _ _ => rfl) (hc.scPair hU hr)

/-- `(a, v, g) ↦ M(T^y_a v) g` is sc-smooth on `B ⊕ (blocks ⊕ F)`. -/
theorem saQJVG_LY_isScSmooth (hB : IsOpen B)
    (h : ∀ l, IsScSmooth (famDom (blocks A δ h0 hmono) B) (famMap fun p => cutF p l)) :
    IsScSmooth {x : (saQJVB_DL δ h0 hmono (A := A) ℂ) 0 | x.1 ∈ B}
      (saQJVG_LYmap J q δ h0 hmono k cutF) := by
  have hT := saQJVG_TY_isScSmooth δ h0 hmono hB h
  have hT' := isScDomain_famDom (X := blocks A δ h0 hmono) hB
  have hU : IsScDomain (saQJVB_DL δ h0 hmono (A := A) ℂ) {x | x.1 ∈ B} :=
    isScDomain_famDom hB
  have h1 := IsScSmooth.comp hU hT' hT ((saQJVB_prL1 δ h0 hmono).isScSmooth hU)
    fun x hx => hx
  have h2 := (saQJVB_prL2 δ h0 hmono (A := A) (W := ℂ)).isScSmooth hU
  have h := IsScSmooth.comp hU (isScDomain_univ _) (saQJVB_M_isScSmooth J q δ h0 hmono k)
    (h1.scPair hU h2) (mapsTo_univ _ _)
  exact IsScSmooth.congr hU (fun _ _ => rfl) h

/-- `(a, v, g) ↦ M¹(T^y_a v) g` is sc-smooth on `B ⊕ (blocks ⊕ F¹)`. -/
theorem saQJVG_L1Y_isScSmooth (hB : IsOpen B)
    (h : ∀ l, IsScSmooth (famDom (blocks A δ h0 hmono) B) (famMap fun p => cutF p l)) :
    IsScSmooth {x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) 0 | x.1 ∈ B}
      (saQJVG_L1Ymap J q δ h0 hmono k cutF) := by
  have hT := saQJVG_TY_isScSmooth δ h0 hmono hB h
  have hT' := isScDomain_famDom (X := blocks A δ h0 hmono) hB
  have hU : IsScDomain (saQJVF_DL1 δ h0 hmono (A := A) ℂ) {x | x.1 ∈ B} :=
    isScDomain_famDom hB
  have h1 := IsScSmooth.comp hU hT' hT ((saQJVF_prL1 δ h0 hmono).isScSmooth hU)
    fun x hx => hx
  have h2 := (saQJVF_prL2 δ h0 hmono (A := A) (W := ℂ)).isScSmooth hU
  have h := IsScSmooth.comp hU (isScDomain_univ _) (saQJVF_M1_isScSmooth J q δ h0 hmono k)
    (h1.scPair hU h2) (mapsTo_univ _ _)
  exact IsScSmooth.congr hU (fun _ _ => rfl) h

/-- `(a, v) ↦ M(T^y_a v)(D_a v)` is sc-smooth on `B ⊕ blocks`. -/
theorem saQJVG_PY_isScSmooth (hB : IsOpen B)
    (h : ∀ l, IsScSmooth (famDom (blocks A δ h0 hmono) B) (famMap fun p => cutF p l)) :
    IsScSmooth (famDom (blocks A δ h0 hmono) B) (saQJVG_PYmap J q δ h0 hmono k cutF) := by
  have hT := saQJVG_TY_isScSmooth δ h0 hmono hB h
  have hD := saQJVCZ_D_isScSmooth δ h0 hmono hB h
  have hU := isScDomain_famDom (X := blocks A δ h0 hmono) hB
  have h := IsScSmooth.comp hU (isScDomain_univ _) (saQJVB_M_isScSmooth J q δ h0 hmono k)
    (hT.scPair hU hD) (mapsTo_univ _ _)
  exact IsScSmooth.congr hU (fun _ _ => rfl) h

/-- `(a, v, v̂, g) ↦ DM(T^y_a v)(T^y_a v̂) g` is sc-smooth on `B ⊕ ((blocks ⊕ blocks) ⊕ F)`. -/
theorem saQJVG_dLY_isScSmooth (hB : IsOpen B)
    (h : ∀ l, IsScSmooth (famDom (blocks A δ h0 hmono) B) (famMap fun p => cutF p l)) :
    IsScSmooth {x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0 | x.1 ∈ B}
      (saQJVG_dLYmap J q δ h0 hmono k cutF) := by
  have hT := saQJVG_TY_isScSmooth δ h0 hmono hB h
  have hT' := isScDomain_famDom (X := blocks A δ h0 hmono) hB
  have hU : IsScDomain (saQJVB_DD δ h0 hmono (A := A) ℂ) {x | x.1 ∈ B} :=
    isScDomain_famDom hB
  have h1 := IsScSmooth.comp hU hT' hT ((saQJVB_pr1 δ h0 hmono).isScSmooth hU)
    fun x hx => hx
  have h2 := IsScSmooth.comp hU hT' hT ((saQJVB_pr2 δ h0 hmono).isScSmooth hU)
    fun x hx => hx
  have h3 := (saQJVB_pr3 δ h0 hmono (A := A) (W := ℂ)).isScSmooth hU
  have h := IsScSmooth.comp hU (isScDomain_univ _) (saQJVB_dM_isScSmooth J q δ h0 hmono k)
    ((h1.scPair hU h2).scPair hU h3) (mapsTo_univ _ _)
  exact IsScSmooth.congr hU (fun _ _ => rfl) h

variable (cutF)

/-- On level `m`, `(a, v, g) ↦ M(T^y_a v) g` is `M(T^y_a v) g` with the level-`m` cut-offs. -/
theorem saQJVG_levelMap_LY (m : ℕ) (x : (saQJVB_DL δ h0 hmono (A := A) ℂ) m) :
    levelMap (saQJVG_LYmap J q δ h0 hmono k cutF) m x =
      saQJV_M J q δ h0 hmono m k (saQJVG_TY δ h0 hmono m (fun l => cutF x.1 l m) x.2.1)
        x.2.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [saQJVB_DL_toBase]
  change (Zs δ h0 hmono 2).toBase m (saQJV_M J q δ h0 hmono m k
      (saQJVG_TScY δ h0 hmono (cutF x.1) m x.2.1) x.2.2) = saQJV_M J q δ h0 hmono 0 k
      (saQJVG_TScY δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2.1))
      ((saQJVB_GS δ h0 hmono E).toBase m x.2.2)
  rw [saQJVB_M_toBase, ScOperator.toBase_comm]

/-- On level `m`, `(a, v, g) ↦ M¹(T^y_a v) g` is `M¹(T^y_a v) g` with the level-`m` cut-offs. -/
theorem saQJVG_levelMap_L1Y (m : ℕ) (x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) m) :
    levelMap (saQJVG_L1Ymap J q δ h0 hmono k cutF) m x =
      saQJVE_M1 J q δ h0 hmono m k (saQJVG_TY δ h0 hmono m (fun l => cutF x.1 l m) x.2.1)
        x.2.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [saQJVF_DL1_toBase]
  change (Zs δ h0 hmono 2).shift.toBase m (saQJVE_M1 J q δ h0 hmono m k
      (saQJVG_TScY δ h0 hmono (cutF x.1) m x.2.1) x.2.2) = saQJVE_M1 J q δ h0 hmono 0 k
      (saQJVG_TScY δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2.1))
      ((saQJVF_GS1 δ h0 hmono E).toBase m x.2.2)
  rw [saQJVF_M1_toBase, ScOperator.toBase_comm]

/-- On level `m`, `(a, v) ↦ M(T^y_a v)(D_a v)` is the same expression on level `m`. -/
theorem saQJVG_levelMap_PY (m : ℕ) (x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m) :
    levelMap (saQJVG_PYmap J q δ h0 hmono k cutF) m x =
      saQJV_M J q δ h0 hmono m k (saQJVG_TY δ h0 hmono m (fun l => cutF x.1 l m) x.2)
        (saQJV_D δ h0 hmono m (fun l => cutF x.1 l m) x.2) := by
  refine levelMap_eq_of_toBase_eq ?_
  have e : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)).toBase m x =
      ((x.1, (blocks A δ h0 hmono).toBase m x.2) :
        ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0) := by
    rw [ScBanach.prod_toBase, ScBanach.const_toBase]
  rw [e]
  change (Zs δ h0 hmono 2).toBase m (saQJV_M J q δ h0 hmono m k
      (saQJVG_TScY δ h0 hmono (cutF x.1) m x.2) (saQJVB_DSc δ h0 hmono (cutF x.1) m x.2)) =
    saQJV_M J q δ h0 hmono 0 k
      (saQJVG_TScY δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2))
      (saQJVB_DSc δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2))
  rw [saQJVB_M_toBase, ScOperator.toBase_comm, ScOperator.toBase_comm]

/-- On level `m`, `(a, v, v̂, g) ↦ DM(T^y_a v)(T^y_a v̂) g` is the same expression on level `m`. -/
theorem saQJVG_levelMap_dLY (m : ℕ) (x : (saQJVB_DD δ h0 hmono (A := A) ℂ) m) :
    levelMap (saQJVG_dLYmap J q δ h0 hmono k cutF) m x =
      saQJV_dM J q δ h0 hmono m k (saQJVG_TY δ h0 hmono m (fun l => cutF x.1 l m) x.2.1.1)
        (saQJVG_TY δ h0 hmono m (fun l => cutF x.1 l m) x.2.1.2) x.2.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [saQJVB_DD_toBase]
  change (Zs δ h0 hmono 2).toBase m (saQJV_dM J q δ h0 hmono m k
      (saQJVG_TScY δ h0 hmono (cutF x.1) m x.2.1.1)
      (saQJVG_TScY δ h0 hmono (cutF x.1) m x.2.1.2) x.2.2) = saQJV_dM J q δ h0 hmono 0 k
      (saQJVG_TScY δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2.1.1))
      (saQJVG_TScY δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2.1.2))
      ((saQJVB_GS δ h0 hmono E).toBase m x.2.2)
  rw [saQJVB_dM_toBase, ScOperator.toBase_comm, ScOperator.toBase_comm]

end Chain

/-! ## 3. The pair maps on the disk -/

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

local notation "Bk" => blocks A δ h0 hmono
local notation "Z2" => Zs δ h0 hmono 2

/-- At `a = 0` the extended `y` gluings make `T^y` the representative at `y`. -/
lemma saQJVG_TY_zero (m : ℕ) :
    saQJVG_TY δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A 0 l m) =
      saQJVD_Tnode δ h0 hmono m (glNodeY A) := by
  rw [(saQJVF_cutF_zero δ h0 hmono A m).2]
  rfl

/-- At `a = 0` the extended `x` gluings make `T` the representative at `x`. -/
lemma saQJVG_T_zero (m : ℕ) :
    saQJV_T δ h0 hmono m (fun l => saQJVCZ_cutXF δ h0 hmono A 0 l m) =
      saQJVD_Tnode δ h0 hmono m (glNodeX A) := by
  rw [(saQJVF_cutF_zero δ h0 hmono A m).1]
  rfl

/-- **The pair map for `L` with the constant at `y`**,
`(a, u, (η⁺, η⁻)) ↦ (M(T_a u) η⁺, M(T^y_a u) η⁻)`. -/
def saQJVG_pairLY :
    ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) 0 → ((Z2).prod Z2) 0 :=
  scPair (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
      saQJVC_parOp (saQJVF_selX δ h0 hmono A) 0)
    (saQJVG_LYmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
      saQJVC_parOp (saQJVF_selY δ h0 hmono A) 0)

/-- **The pair map for `L` with the constant at `y`, on the disk**: sc-smooth on
`{|a| < 1/2} ⊕ (blocks ⊕ (F ⊕ F))`; on level `m`, inside the disk, it is
`(M(T_a u) η⁺, M(T^y_a u) η⁻)` with the extended gluings; at `a = 0` it is
`(A(u⁺) η⁺, A(u⁻) η⁻)` for every block `u`, `u^j = (c_j(u), r_j(u))`. -/
theorem saQJVG_pairLY_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVG_pairLY J q δ h0 hmono k A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_pairLY J q δ h0 hmono k A) m x =
        ((saQJV_M J q δ h0 hmono m k
            (saQJV_T δ h0 hmono m (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2.1) x.2.2.1,
          saQJV_M J q δ h0 hmono m k
            (saQJVG_TY δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2.1)
            x.2.2.2) : ((Z2).prod Z2) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m), x.1 = 0 →
      levelMap (saQJVG_pairLY J q δ h0 hmono k A) m x =
        ((saQJV_M J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeX A) x.2.1) x.2.2.1,
          saQJV_M J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeY A) x.2.1) x.2.2.2) :
          ((Z2).prod Z2) m) := by
  have hB := isOpen_ballπ (ContinuousLinearMap.id ℝ ℂ)
  obtain ⟨⟨hX, -, hXl⟩, -, -, -⟩ := saQJVCZ_prop412_LP_disk J q δ h0 hmono k A
  have hY := saQJVG_LY_isScSmooth J q δ h0 hmono k hB fun l =>
    saQJVCZ_cutYE_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l
  have hU := saQJVC_isScDomain_disk (saQJVF_LB δ h0 hmono A)
  have hfX := saQJVC_restrictDisk_isScSmooth (saQJVF_selX δ h0 hmono A) hX
  have hfY := saQJVC_restrictDisk_isScSmooth (saQJVF_selY δ h0 hmono A) hY
  have hlev : ∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_pairLY J q δ h0 hmono k A) m x =
        ((saQJV_M J q δ h0 hmono m k
            (saQJV_T δ h0 hmono m (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2.1) x.2.2.1,
          saQJV_M J q δ h0 hmono m k
            (saQJVG_TY δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2.1)
            x.2.2.2) : ((Z2).prod Z2) m) := fun m x hx => by
    rw [saQJVG_pairLY, IsSc0.levelMap_scPair (hfX 0).isSc0 (hfY 0).isSc0
      (saQJVD_mem_lvlSet_disk hx), saQJVC_levelMap_restrict, saQJVC_levelMap_restrict,
      hXl, saQJVG_levelMap_LY]
    rfl
  refine ⟨hfX.scPair hU hfY, hlev, fun m x hx => ?_⟩
  have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
  rw [hlev m x hx', hx, saQJVG_T_zero, saQJVG_TY_zero]

/-- **The pair map for `L¹` with the constant at `y`**, `η^± ∈ F¹`. -/
def saQJVG_pairL1Y :
    ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) 0 →
      ((Z2).shift.prod (Z2).shift) 0 :=
  scPair (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
      saQJVC_parOp (saQJVF_selX1 δ h0 hmono A) 0)
    (saQJVG_L1Ymap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
      saQJVC_parOp (saQJVF_selY1 δ h0 hmono A) 0)

/-- **The pair map for `L¹` with the constant at `y`, on the disk**: sc-smooth on
`{|a| < 1/2} ⊕ (blocks ⊕ (F¹ ⊕ F¹))`, with level maps inside the disk; at `a = 0` it is
`(A(u⁺) η⁺, A(u⁻) η⁻)` on `F_{m+1}` for every block `u` on level `m`. -/
theorem saQJVG_pairL1Y_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVG_pairL1Y J q δ h0 hmono k A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_pairL1Y J q δ h0 hmono k A) m x =
        ((saQJVE_M1 J q δ h0 hmono m k
            (saQJV_T δ h0 hmono m (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2.1) x.2.2.1,
          saQJVE_M1 J q δ h0 hmono m k
            (saQJVG_TY δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2.1)
            x.2.2.2) : ((Z2).shift.prod (Z2).shift) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m), x.1 = 0 →
      levelMap (saQJVG_pairL1Y J q δ h0 hmono k A) m x =
        ((saQJVE_M1 J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeX A) x.2.1) x.2.2.1,
          saQJVE_M1 J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeY A) x.2.1) x.2.2.2) :
          ((Z2).shift.prod (Z2).shift) m) := by
  have hB := isOpen_ballπ (ContinuousLinearMap.id ℝ ℂ)
  obtain ⟨⟨hX, hXl, -, -⟩, -⟩ := saQJVF_prop412_one_sc_disk J q δ h0 hmono k A
  have hY := saQJVG_L1Y_isScSmooth J q δ h0 hmono k hB fun l =>
    saQJVCZ_cutYE_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l
  have hU := saQJVC_isScDomain_disk (saQJVF_LB1 δ h0 hmono A)
  have hfX := saQJVC_restrictDisk_isScSmooth (saQJVF_selX1 δ h0 hmono A) hX
  have hfY := saQJVC_restrictDisk_isScSmooth (saQJVF_selY1 δ h0 hmono A) hY
  have hlev : ∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_pairL1Y J q δ h0 hmono k A) m x =
        ((saQJVE_M1 J q δ h0 hmono m k
            (saQJV_T δ h0 hmono m (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2.1) x.2.2.1,
          saQJVE_M1 J q δ h0 hmono m k
            (saQJVG_TY δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2.1)
            x.2.2.2) : ((Z2).shift.prod (Z2).shift) m) := fun m x hx => by
    rw [saQJVG_pairL1Y, IsSc0.levelMap_scPair (hfX 0).isSc0 (hfY 0).isSc0
      (saQJVD_mem_lvlSet_disk hx), saQJVC_levelMap_restrict, saQJVC_levelMap_restrict,
      hXl, saQJVG_levelMap_L1Y]
    rfl
  refine ⟨hfX.scPair hU hfY, hlev, fun m x hx => ?_⟩
  have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
  rw [hlev m x hx', hx, saQJVG_T_zero, saQJVG_TY_zero]

/-- **The pair map for `P` with the constant at `y`**, `(a, u) ↦ (P^x_a(u), M(T^y_a u)(D^y_a u))`.
-/
def saQJVG_pairPY : ((ScBanach.const ℂ).prod Bk) 0 → ((Z2).prod Z2) 0 :=
  scPair (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A))
    (saQJVG_PYmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A))

/-- **The pair map for `P` with the constant at `y`, on the disk**: sc-smooth on
`{|a| < 1/2} ⊕ blocks`, with level maps inside the disk; at `a = 0` it is
`(M(u⁺)(D_x u), M(u⁻)(D_y u))` for every block `u`, the coordinate `k` of `(P(u⁺), P(u⁻))`. -/
theorem saQJVG_pairPY_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod Bk) 0 | ‖x.1‖ < 1 / 2}
      (saQJVG_pairPY J q δ h0 hmono k A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod Bk) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_pairPY J q δ h0 hmono k A) m x =
        ((saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2,
          saQJV_M J q δ h0 hmono m k
            (saQJVG_TY δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2)
            (saQJV_D δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2)) :
          ((Z2).prod Z2) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod Bk) m), x.1 = 0 →
      levelMap (saQJVG_pairPY J q δ h0 hmono k A) m x =
        ((saQJV_M J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeX A) x.2)
            (saQJV_D δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeX A, l)) x.2),
          saQJV_M J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeY A) x.2)
            (saQJV_D δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) x.2)) :
          ((Z2).prod Z2) m) := by
  have hB := isOpen_ballπ (ContinuousLinearMap.id ℝ ℂ)
  obtain ⟨-, -, ⟨hX, -, hXl⟩, -⟩ := saQJVCZ_prop412_LP_disk J q δ h0 hmono k A
  have hY := saQJVG_PY_isScSmooth J q δ h0 hmono k hB fun l =>
    saQJVCZ_cutYE_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l
  have hU := saQJVC_isScDomain_disk Bk
  have hlev : ∀ m (x : ((ScBanach.const ℂ).prod Bk) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_pairPY J q δ h0 hmono k A) m x =
        ((saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2,
          saQJV_M J q δ h0 hmono m k
            (saQJVG_TY δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2)
            (saQJV_D δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2)) :
          ((Z2).prod Z2) m) := fun m x hx => by
    rw [saQJVG_pairPY, IsSc0.levelMap_scPair (hX 0).isSc0 (hY 0).isSc0
      (saQJVD_mem_lvlSet_disk hx), hXl, saQJVG_levelMap_PY]
  refine ⟨hX.scPair hU hY, hlev, fun m x hx => ?_⟩
  have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
  rw [hlev m x hx', hx, saQJVG_TY_zero, (saQJVF_cutF_zero δ h0 hmono A m).2]
  change ((saQJV_M J q δ h0 hmono m k
      (saQJV_T δ h0 hmono m (fun l => saQJVCZ_cutXF δ h0 hmono A 0 l m) x.2)
      (saQJV_D δ h0 hmono m (fun l => saQJVCZ_cutXF δ h0 hmono A 0 l m) x.2), _) :
        ((Z2).prod Z2) m) = _
  rw [saQJVG_T_zero, (saQJVF_cutF_zero δ h0 hmono A m).1]

/-- **The pair map for `DL` with the constant at `y`**,
`(a, u, û, (η⁺, η⁻)) ↦ (DL^x_a(u) û · η⁺, DM(T^y_a u)(T^y_a û) η⁻)`. -/
def saQJVG_pairDLY :
    ((ScBanach.const ℂ).prod (saQJVD_PB δ h0 hmono A)) 0 → ((Z2).prod Z2) 0 :=
  scPair (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
      saQJVC_parOp (saQJVD_selX δ h0 hmono A) 0)
    (saQJVG_dLYmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
      saQJVC_parOp (saQJVD_selY δ h0 hmono A) 0)

/-- **The pair map for `DL` with the constant at `y`, on the disk**: sc-smooth on
`{|a| < 1/2} ⊕ ((blocks ⊕ blocks) ⊕ (F ⊕ F))`, with level maps inside the disk; at `a = 0` it
is `([DA(u⁺) û⁺] η⁺, [DA(u⁻) û⁻] η⁻)` for all blocks `u, û` (p. 168). -/
theorem saQJVG_pairDLY_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVD_PB δ h0 hmono A)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVG_pairDLY J q δ h0 hmono k A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod (saQJVD_PB δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_pairDLY J q δ h0 hmono k A) m x =
        ((saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1.1 x.2.1.2 x.2.2.1,
          saQJV_dM J q δ h0 hmono m k
            (saQJVG_TY δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2.1.1)
            (saQJVG_TY δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2.1.2)
            x.2.2.2) : ((Z2).prod Z2) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod (saQJVD_PB δ h0 hmono A)) m), x.1 = 0 →
      levelMap (saQJVG_pairDLY J q δ h0 hmono k A) m x =
        ((saQJV_dM J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeX A) x.2.1.1)
            (saQJVD_Tnode δ h0 hmono m (glNodeX A) x.2.1.2) x.2.2.1,
          saQJV_dM J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeY A) x.2.1.1)
            (saQJVD_Tnode δ h0 hmono m (glNodeY A) x.2.1.2) x.2.2.2) :
          ((Z2).prod Z2) m) := by
  have hB := isOpen_ballπ (ContinuousLinearMap.id ℝ ℂ)
  obtain ⟨⟨hX, -, -, hXl⟩, -⟩ := saQJVCZ_prop412_two_disk J q δ h0 hmono k A
  have hY := saQJVG_dLY_isScSmooth J q δ h0 hmono k hB fun l =>
    saQJVCZ_cutYE_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l
  have hU := saQJVC_isScDomain_disk (saQJVD_PB δ h0 hmono A)
  have hfX := saQJVC_restrictDisk_isScSmooth (saQJVD_selX δ h0 hmono A) hX
  have hfY := saQJVC_restrictDisk_isScSmooth (saQJVD_selY δ h0 hmono A) hY
  have hlev : ∀ m (x : ((ScBanach.const ℂ).prod (saQJVD_PB δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_pairDLY J q δ h0 hmono k A) m x =
        ((saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1.1 x.2.1.2 x.2.2.1,
          saQJV_dM J q δ h0 hmono m k
            (saQJVG_TY δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2.1.1)
            (saQJVG_TY δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2.1.2)
            x.2.2.2) : ((Z2).prod Z2) m) := fun m x hx => by
    rw [saQJVG_pairDLY, IsSc0.levelMap_scPair (hfX 0).isSc0 (hfY 0).isSc0
      (saQJVD_mem_lvlSet_disk hx), saQJVC_levelMap_restrict, saQJVC_levelMap_restrict,
      hXl, saQJVG_levelMap_dLY]
    rfl
  refine ⟨hfX.scPair hU hfY, hlev, fun m x hx => ?_⟩
  have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
  rw [hlev m x hx', hx, saQJVG_TY_zero]
  change ((saQJV_dM J q δ h0 hmono m k
      (saQJV_T δ h0 hmono m (fun l => saQJVCZ_cutXF δ h0 hmono A 0 l m) x.2.1.1)
      (saQJV_T δ h0 hmono m (fun l => saQJVCZ_cutXF δ h0 hmono A 0 l m) x.2.1.2) x.2.2.1, _) :
        ((Z2).prod Z2) m) = _
  rw [saQJVG_T_zero]

end Pair

/-! ## 4. On the section scale the new pair maps are the old ones -/

section Sec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))

local notation "SP" => sectionSpace

/-- Two pairs with the same first component agree after `T` when their second components do. -/
lemma saQJVG_scPair_comp {X Y F G : ScBanach} (T : X 0 → Y 0) (f : Y 0 → F 0)
    {g₁ g₂ : Y 0 → G 0} (h : ∀ x, g₁ (T x) = g₂ (T x)) :
    scPair f g₁ ∘ T = scPair f g₂ ∘ T :=
  funext fun x => Prod.ext rfl (h x)

variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
  (cutF : ℂ → Fin (Module.finrank ℝ E) → ScOperator (blocks A δ h0 hmono) (Zs δ h0 hmono 3))

/-- On sections `T^y = T` as sc-operators, on level `0`. -/
lemma saQJVG_TScY_sec (cut : Fin (Module.finrank ℝ E) → ScOperator (blocks A δ h0 hmono)
      (Zs δ h0 hmono 3)) {v : (blocks A δ h0 hmono) 0}
    (hv : (blocks A δ h0 hmono).toBase 0 v ∈ SP A δ h0 hmono) :
    saQJVG_TScY δ h0 hmono cut 0 v = saQJVB_TSc δ h0 hmono cut 0 v :=
  saQJVG_TY_sec δ h0 hmono 0 (fun l => cut l 0) hv

/-- On sections, `M(T^y_a v) g = L_a(v) g`. -/
lemma saQJVG_LYmap_sec (x : (saQJVB_DL δ h0 hmono (A := A) ℂ) 0)
    (hx : (blocks A δ h0 hmono).toBase 0 x.2.1 ∈ SP A δ h0 hmono) :
    saQJVG_LYmap J q δ h0 hmono k cutF x = saQJVCZ_Lmap J q δ h0 hmono k cutF x := by
  change saQJV_M J q δ h0 hmono 0 k (saQJVG_TScY δ h0 hmono (cutF x.1) 0 x.2.1) x.2.2 =
    saQJV_M J q δ h0 hmono 0 k (saQJVB_TSc δ h0 hmono (cutF x.1) 0 x.2.1) x.2.2
  rw [saQJVG_TScY_sec δ h0 hmono _ hx]

/-- On sections, `M¹(T^y_a v) g = L¹_a(v) g`. -/
lemma saQJVG_L1Ymap_sec (x : (saQJVF_DL1 δ h0 hmono (A := A) ℂ) 0)
    (hx : (blocks A δ h0 hmono).toBase 0 x.2.1 ∈ SP A δ h0 hmono) :
    saQJVG_L1Ymap J q δ h0 hmono k cutF x = saQJVF_L1map J q δ h0 hmono k cutF x := by
  change saQJVE_M1 J q δ h0 hmono 0 k (saQJVG_TScY δ h0 hmono (cutF x.1) 0 x.2.1) x.2.2 =
    saQJVE_M1 J q δ h0 hmono 0 k (saQJVB_TSc δ h0 hmono (cutF x.1) 0 x.2.1) x.2.2
  rw [saQJVG_TScY_sec δ h0 hmono _ hx]

/-- On sections, `M(T^y_a v)(D_a v) = P_a(v)`. -/
lemma saQJVG_PYmap_sec (x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0)
    (hx : (blocks A δ h0 hmono).toBase 0 x.2 ∈ SP A δ h0 hmono) :
    saQJVG_PYmap J q δ h0 hmono k cutF x = saQJVCZ_Pmap J q δ h0 hmono k cutF x := by
  change saQJV_M J q δ h0 hmono 0 k (saQJVG_TScY δ h0 hmono (cutF x.1) 0 x.2)
      (saQJVB_DSc δ h0 hmono (cutF x.1) 0 x.2) =
    saQJV_M J q δ h0 hmono 0 k (saQJVB_TSc δ h0 hmono (cutF x.1) 0 x.2)
      (saQJVB_DSc δ h0 hmono (cutF x.1) 0 x.2)
  rw [saQJVG_TScY_sec δ h0 hmono _ hx]

/-- On sections, `DM(T^y_a v)(T^y_a v̂) g = DL_a(v) v̂ · g`. -/
lemma saQJVG_dLYmap_sec (x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0)
    (hx : (blocks A δ h0 hmono).toBase 0 x.2.1.1 ∈ SP A δ h0 hmono)
    (hx' : (blocks A δ h0 hmono).toBase 0 x.2.1.2 ∈ SP A δ h0 hmono) :
    saQJVG_dLYmap J q δ h0 hmono k cutF x = saQJVCZ_dLmap J q δ h0 hmono k cutF x := by
  rw [saQJVCZ_dLmap_eq]
  change saQJV_dM J q δ h0 hmono 0 k (saQJVG_TScY δ h0 hmono (cutF x.1) 0 x.2.1.1)
      (saQJVG_TScY δ h0 hmono (cutF x.1) 0 x.2.1.2) x.2.2 = _
  rw [saQJVG_TScY_sec δ h0 hmono _ hx, saQJVG_TScY_sec δ h0 hmono _ hx']

variable (A) (hS : SectionsDense A δ h0 hmono)

local notation "ι" => saQJVC_secIncl δ h0 hmono hS

/-- **On sections the pair map for `L` with the constant at `y` is `saQJVF_pairL`.** -/
theorem saQJVG_pairLY_sec_eq :
    saQJVG_pairLY J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVG_inclLB δ h0 hmono hS) 0 =
      saQJVF_pairL J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVG_inclLB δ h0 hmono hS) 0 :=
  saQJVG_scPair_comp _ _ fun x =>
    saQJVG_LYmap_sec J q δ h0 hmono k _ _ (saQJVC_secIncl_toBase_mem δ h0 hmono hS 0 x.2.1)

/-- **On sections the pair map for `L¹` with the constant at `y` is `saQJVF_pairL1`.** -/
theorem saQJVG_pairL1Y_sec_eq :
    saQJVG_pairL1Y J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVG_inclLB1 δ h0 hmono hS) 0 =
      saQJVF_pairL1 J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVG_inclLB1 δ h0 hmono hS) 0 :=
  saQJVG_scPair_comp _ _ fun x =>
    saQJVG_L1Ymap_sec J q δ h0 hmono k _ _ (saQJVC_secIncl_toBase_mem δ h0 hmono hS 0 x.2.1)

/-- **On sections the pair map for `P` with the constant at `y` is `saQJVF_pairP`.** -/
theorem saQJVG_pairPY_sec_eq :
    saQJVG_pairPY J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0 =
      saQJVF_pairP J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0 :=
  saQJVG_scPair_comp _ _ fun x =>
    saQJVG_PYmap_sec J q δ h0 hmono k _ _ (saQJVC_secIncl_toBase_mem δ h0 hmono hS 0 x.2)

/-- **On sections the pair map for `DL` with the constant at `y` is `saQJVD_pairMap`.** -/
theorem saQJVG_pairDLY_sec_eq :
    saQJVG_pairDLY J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVD_inclP δ h0 hmono A hS) 0 =
      saQJVD_pairMap J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVD_inclP δ h0 hmono A hS) 0 :=
  saQJVG_scPair_comp _ _ fun x =>
    saQJVG_dLYmap_sec J q δ h0 hmono k _ _ (saQJVC_secIncl_toBase_mem δ h0 hmono hS 0 x.2.1.1)
      (saQJVC_secIncl_toBase_mem δ h0 hmono hS 0 x.2.1.2)

/-- **The pair maps with the constant at `y`, on the section scale**: sc-smooth on the disk,
with the level maps of `saQJVG_pairL_sec`, `saQJVG_pairL1_sec`, `saQJVG_pairP_sec` and
`saQJVD_pair_disk_sec` (the maps are equal there). -/
theorem saQJVG_pairY_disk_sec :
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVG_LS δ h0 hmono hS)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVG_pairLY J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVG_inclLB δ h0 hmono hS) 0) ∧
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVG_LS1 δ h0 hmono hS)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVG_pairL1Y J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVG_inclLB1 δ h0 hmono hS) 0) ∧
    IsScSmooth {x : ((ScBanach.const ℂ).prod (sectionSc A δ h0 hmono hS)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVG_pairPY J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0) ∧
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVD_PS δ h0 hmono A hS)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVG_pairDLY J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVD_inclP δ h0 hmono A hS) 0) := by
  rw [saQJVG_pairLY_sec_eq, saQJVG_pairL1Y_sec_eq, saQJVG_pairPY_sec_eq, saQJVG_pairDLY_sec_eq]
  exact ⟨(saQJVG_pairL_sec J q δ h0 hmono k A hS).1, (saQJVG_pairL1_sec J q δ h0 hmono k A hS).1,
    (saQJVG_pairP_sec J q δ h0 hmono k A hS).1, (saQJVD_pair_disk_sec J q δ h0 hmono k A hS).1⟩

end Sec

end GWMemoir
