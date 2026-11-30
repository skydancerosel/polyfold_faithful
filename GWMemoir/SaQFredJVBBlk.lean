import GWMemoir.SaQFredJVAProd

/-!
# Prop 4.12 (2) jointly in `a`: the cut-off gluing of the neck blocks, `T_a` and `D_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2) (p. 107)
and its proof (pp. 165–169).

`SaQFredJVAProd.lean` shows that the cut-off gluing of a pair of cylinder functions is
sc-smooth jointly in `(R, ϑ)`.  Here the pair is the pair of neck blocks
`(w_{jx,l}(v), w_{jy,l}(v))` of a tuple of blocks `v`, and the result is connected to the
level-`m` maps `glCutG`, `glCutY` of `GlueCut.lean`, `GlueCutY.lean` on every level.

* Finite products on the scale: the projections and the inclusions of `finPiSc F`
  (`saQJVB_projSc`, `saQJVB_singleSc`), and **`saQJVB_isScSmooth_pi`**: a map into a finite
  product is sc-smooth when each of its coordinates is.
* The neck blocks as sc-operators on the block scale `blocks A δ h0 hmono`
  (`saQJVB_neckWSc`, `saQJVB_neckCSc`).
* For each `p = (R, ϑ)`, the cut-off gluings as sc-operators `blocks → H^{3+m,δ_m}`
  (`saQJVB_cutXSc`, `saQJVB_cutYSc`), whose level-`m` maps are `glCutG … m l` and
  `glCutY … m l` (`saQJVB_cutXSc_lvl`, `saQJVB_cutYSc_lvl`); their families are sc-smooth on
  `ℝ² ⊕ blocks` (`saQJVB_cutX_isScSmooth`, `saQJVB_cutY_isScSmooth`), from
  `saQJVA_glue_isScSmooth`, `saQJVA_glueY_isScSmooth`.
* **`T_a` and `D_a` jointly**: for each `p`, `T_p` and `D_p` are sc-operators whose level-`m`
  maps are `saQJV_T … m (saQJV_cutX … m A R ϑ)` and `saQJV_D …` (`saQJVB_TSc_lvlX`,
  `saQJVB_DSc_lvlX`, and `saQJVB_TSc_lvlY`, `saQJVB_DSc_lvlY` with `saQJV_cutY`); the maps
  `(p, v) ↦ T_p v`, `(p, v) ↦ D_p v` are sc-smooth on `ℝ² ⊕ blocks` for every family of cut-offs
  whose coordinates are (`saQJVB_T_isScSmooth_of`, `saQJVB_D_isScSmooth_of`), in particular for
  the `x` and the `y` gluings (`saQJVB_TD_isScSmoothX`, `saQJVB_TD_isScSmoothY`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (Zs famMap famDom δ_nonneg mulHL reflH IsCutoff βa dsZ dtZ
  isCutoff_stdCutoff toBase_famMap levelMap_famMap)

noncomputable section

namespace GWMemoir

/-! ## 1. Finite products on the scale -/

section Pi

variable {ι : Type} [Fintype ι] (F : ι → ScBanach)

/-- The projection `∏ F_i → F_i` as an sc-operator. -/
def saQJVB_projSc (i : ι) : ScOperator (finPiSc F) (F i) where
  lvl m := ContinuousLinearMap.proj (R := ℝ) (φ := fun i => F i m) i
  incl_comm _ _ := rfl

/-- The inclusion `F_i → ∏ F_i` as an sc-operator. -/
def saQJVB_singleSc [DecidableEq ι] (i : ι) : ScOperator (F i) (finPiSc F) where
  lvl m := ContinuousLinearMap.single ℝ (fun i => F i m) i
  incl_comm m x := by
    funext j
    change (F j).incl m (Pi.single (M := fun i => F i (m + 1)) i x j) =
      Pi.single (M := fun i => F i m) i ((F i).incl m x) j
    by_cases h : j = i
    · subst h; simp only [Pi.single_eq_same]
    · simp only [Pi.single_eq_of_ne h, map_zero]

variable {F}

/-- **A map into a finite product is sc-smooth when each coordinate is.** -/
theorem saQJVB_isScSmooth_pi {E : ScBanach} {U : Set (E 0)} (hU : IsScDomain E U)
    {f : ∀ i, E 0 → F i 0} (hf : ∀ i, IsScSmooth U (f i)) :
    IsScSmooth (F := finPiSc F) U (fun x => (fun i => f i x : (finPiSc F) 0)) := by
  classical
  have h : IsScSmooth (F := finPiSc F) U
      (fun x => ∑ i ∈ Finset.univ, saQJVB_singleSc F i 0 (f i x)) :=
    IsScSmooth.finsetSum hU Finset.univ fun i _ =>
      IsScSmooth.comp hU (isScDomain_univ _) ((saQJVB_singleSc F i).isScSmooth
        (isScDomain_univ _)) (hf i) (mapsTo_univ _ _)
  refine IsScSmooth.congr hU (fun x _ => ?_) h
  funext j
  change (∑ i ∈ Finset.univ, Pi.single (M := fun i => F i 0) i (f i x)) j = f j x
  rw [Finset.sum_apply, Finset.sum_pi_single, if_pos (Finset.mem_univ _)]

end Pi

/-! ## 2. The neck blocks as sc-operators -/

section Blocks

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}

/-- The neck remainder `w_{j,k}` as an sc-operator `blocks → H^{3+m,δ_m}`. -/
def saQJVB_neckWSc (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ScOperator (blocks A δ h0 hmono) (Zs δ h0 hmono 3) where
  lvl m := neckWL δ h0 hmono m jk
  incl_comm _ _ := rfl

/-- The neck constant `c_{j,k}` as an sc-operator `blocks → ℝ`. -/
def saQJVB_neckCSc (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ScOperator (blocks A δ h0 hmono) (ScBanach.const ℝ) where
  lvl m := neckCL δ h0 hmono m jk
  incl_comm _ _ := rfl

/-- The pair of neck blocks `(p, v) ↦ (p, (w_{jx,l} v, w_{jy,l} v))`. -/
def saQJVB_pairSc (jx jy : Fin A.nn) (l : Fin (Module.finrank ℝ E)) :
    ScOperator ((ScBanach.const (ℝ × ℝ)).prod (blocks A δ h0 hmono))
      (saQJVA_DomSc 3 δ h0 hmono) where
  lvl m := (ContinuousLinearMap.fst ℝ _ _).prod
    (((neckWL δ h0 hmono m (jx, l)).prod (neckWL δ h0 hmono m (jy, l))).comp
      (ContinuousLinearMap.snd ℝ _ _))
  incl_comm _ _ := rfl

end Blocks

/-! ## 3. The cut-off gluings of the neck blocks -/

section Cut

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
  {β : ℝ → ℝ} (hβ : IsCutoff β) (jx jy : Fin A.nn) (l : Fin (Module.finrank ℝ E))

local notation "Bk" => blocks A δ h0 hmono
local notation "Z3" => Zs δ h0 hmono 3

/-- `β_R w_{jx,l} + (1 - β_R) w_{jy,l}(R - s, ϑ - t)` as an sc-operator, `p = (R, ϑ)`. -/
def saQJVB_glueWSc (p : ℝ × ℝ) : ScOperator Bk Z3 :=
  (saQJVA_mulSc (saQJVA_cbdd_β hβ) 3 δ h0 hmono (p.1 / 2)).comp
      (saQJVB_neckWSc δ h0 hmono (jx, l)) +
    (saQJVA_mulSc (saQJVA_cbdd_1β hβ) 3 δ h0 hmono (p.1 / 2)).comp
      ((saQJVA_reflSc 3 δ h0 hmono p).comp (saQJVB_neckWSc δ h0 hmono (jy, l)))

/-- **The `x` cut-off gluing** `β_{R+4} (β_R w_{jx,l} + (1 - β_R) w_{jy,l}(R - s, ϑ - t))` as an
sc-operator. -/
def saQJVB_cutXSc (p : ℝ × ℝ) : ScOperator Bk Z3 :=
  (saQJVA_mulSc (saQJVA_cbdd_β hβ) 3 δ h0 hmono ((p.1 + 4) / 2)).comp
    (saQJVB_glueWSc δ h0 hmono hβ jx jy l p)

/-- **The `y` cut-off gluing**, read at `(R - s, ϑ - t)`, as an sc-operator. -/
def saQJVB_cutYSc (p : ℝ × ℝ) : ScOperator Bk Z3 :=
  (saQJVA_reflSc 3 δ h0 hmono p).comp
    ((saQJVA_mulSc (saQJVA_cbdd_1β hβ) 3 δ h0 hmono ((p.1 - 4) / 2)).comp
      (saQJVB_glueWSc δ h0 hmono hβ jx jy l p))

/-- On level `m`, `saQJVB_glueWSc` is `glGlueW`. -/
lemma saQJVB_glueWSc_lvl (p : ℝ × ℝ) (m : ℕ) :
    saQJVB_glueWSc δ h0 hmono hβ jx jy l p m = glGlueW δ h0 hmono hβ p.1 p.2 jx jy m l := rfl

/-- **On level `m`, the `x` gluing family is `glCutG`.** -/
theorem saQJVB_cutXSc_lvl (p : ℝ × ℝ) (m : ℕ) :
    saQJVB_cutXSc δ h0 hmono hβ jx jy l p m = glCutG δ h0 hmono hβ p.1 p.2 jx jy m l := rfl

/-- **On level `m`, the `y` gluing family is `glCutY`.** -/
theorem saQJVB_cutYSc_lvl (p : ℝ × ℝ) (m : ℕ) :
    saQJVB_cutYSc δ h0 hmono hβ jx jy l p m = glCutY δ h0 hmono hβ p.1 p.2 jx jy m l := rfl

/-- On level `0`, the `x` gluing of the blocks is `saQJVA_glue` of the pair of neck blocks. -/
lemma saQJVB_cutX_eq_glue (x : ((ScBanach.const (ℝ × ℝ)).prod Bk) 0) :
    famMap (saQJVB_cutXSc δ h0 hmono hβ jx jy l) x =
      saQJVA_glue 3 δ h0 hmono hβ (saQJVB_pairSc δ h0 hmono jx jy l 0 x) := by
  change saQJVA_mulSc (saQJVA_cbdd_β hβ) 3 δ h0 hmono ((x.1.1 + 4) / 2) 0
      (saQJVA_mulSc (saQJVA_cbdd_β hβ) 3 δ h0 hmono (x.1.1 / 2) 0
          (neckWL δ h0 hmono 0 (jx, l) x.2) +
        saQJVA_mulSc (saQJVA_cbdd_1β hβ) 3 δ h0 hmono (x.1.1 / 2) 0
          (reflH x.1.1 x.1.2 (neckWL δ h0 hmono 0 (jy, l) x.2))) = _
  rfl

/-- On level `0`, the `y` gluing of the blocks is `saQJVA_glueY` of the pair of neck blocks. -/
lemma saQJVB_cutY_eq_glueY (x : ((ScBanach.const (ℝ × ℝ)).prod Bk) 0) :
    famMap (saQJVB_cutYSc δ h0 hmono hβ jx jy l) x =
      saQJVA_glueY 3 δ h0 hmono hβ (saQJVB_pairSc δ h0 hmono jx jy l 0 x) := rfl

/-- **The `x` cut-off gluing of the neck blocks is sc-smooth jointly in `(R, ϑ)`** on
`ℝ² ⊕ blocks`. -/
theorem saQJVB_cutX_isScSmooth :
    IsScSmooth (univ : Set (((ScBanach.const (ℝ × ℝ)).prod Bk) 0))
      (famMap (saQJVB_cutXSc δ h0 hmono hβ jx jy l)) := by
  have h := IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _)
    (saQJVA_glue_isScSmooth 3 δ h0 hmono hβ)
    ((saQJVB_pairSc δ h0 hmono jx jy l).isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)
  exact IsScSmooth.congr (isScDomain_univ _)
    (fun x _ => (saQJVB_cutX_eq_glue δ h0 hmono hβ jx jy l x).symm) h

/-- **The `y` cut-off gluing of the neck blocks is sc-smooth jointly in `(R, ϑ)`.** -/
theorem saQJVB_cutY_isScSmooth :
    IsScSmooth (univ : Set (((ScBanach.const (ℝ × ℝ)).prod Bk) 0))
      (famMap (saQJVB_cutYSc δ h0 hmono hβ jx jy l)) := by
  have h := IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _)
    (saQJVA_glueY_isScSmooth 3 δ h0 hmono hβ)
    ((saQJVB_pairSc δ h0 hmono jx jy l).isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)
  exact IsScSmooth.congr (isScDomain_univ _)
    (fun x _ => (saQJVB_cutY_eq_glueY δ h0 hmono hβ jx jy l x).symm) h

end Cut

/-! ## 4. `T_a` and `D_a` jointly in `a` -/

section TD

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}

/-- The target scale of `T_a`: `ℝⁿ ⊕ (H^{3+m,δ_m})ⁿ`. -/
abbrev saQJVB_TS (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ScBanach :=
  (ScBanach.const (Fin (Module.finrank ℝ E) → ℝ)).prod
    (finPiSc fun _ : Fin (Module.finrank ℝ E) => Zs δ h0 hmono 3)

/-- The target scale of `D_a`: `(H^{2+m,δ_m})^{n ⊕ n}`. -/
abbrev saQJVB_GS (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ScBanach :=
  finPiSc fun _ : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) => Zs δ h0 hmono 2

/-- The asymptotic constants `c(v) = (c_{jx,l}(v))_l` as an sc-operator `blocks → ℝⁿ`. -/
def saQJVB_constSc :
    ScOperator (blocks A δ h0 hmono) (ScBanach.const (Fin (Module.finrank ℝ E) → ℝ)) where
  lvl m := ContinuousLinearMap.pi fun l => neckCL δ h0 hmono m (glNodeX A, l)
  incl_comm _ _ := rfl

lemma saQJVB_dt_lvl (m : ℕ) : (dtZ δ h0 hmono 2) m = dHL δ h0 hmono m 1 := rfl

lemma saQJVB_ds_lvl (m : ℕ) : (dsZ δ h0 hmono 2) m = dHL δ h0 hmono m 0 := rfl

variable (cut : Fin (Module.finrank ℝ E) → ScOperator (blocks A δ h0 hmono) (Zs δ h0 hmono 3))

/-- **`T = (c, r)`** as an sc-operator, for a family of sc-operators `r = (cut_l)_l`. -/
def saQJVB_TSc : ScOperator (blocks A δ h0 hmono) (saQJVB_TS δ h0 hmono E) where
  lvl m := saQJV_T δ h0 hmono m (fun l => cut l m)
  incl_comm m v := Prod.ext rfl (funext fun l => (cut l).incl_comm m v)

/-- **`D = (∂_t r, ∂_s r)`** as an sc-operator. -/
def saQJVB_DSc : ScOperator (blocks A δ h0 hmono) (saQJVB_GS δ h0 hmono E) where
  lvl m := saQJV_D δ h0 hmono m (fun l => cut l m)
  incl_comm m v := by
    funext i
    rcases i with l | l
    · exact ((dtZ δ h0 hmono 2).incl_comm m (cut l (m + 1) v)).trans
        (congrArg ((dtZ δ h0 hmono 2) m) ((cut l).incl_comm m v))
    · exact ((dsZ δ h0 hmono 2).incl_comm m (cut l (m + 1) v)).trans
        (congrArg ((dsZ δ h0 hmono 2) m) ((cut l).incl_comm m v))

/-- The domain scale `ℝ² ⊕ blocks`. -/
abbrev saQJVB_PB : ScBanach := (ScBanach.const (ℝ × ℝ)).prod (blocks A δ h0 hmono)

variable {δ h0 hmono}
variable (cutF : ℝ × ℝ → Fin (Module.finrank ℝ E) → ScOperator (blocks A δ h0 hmono)
  (Zs δ h0 hmono 3))

/-- **`(p, v) ↦ T_p v` is sc-smooth** on `ℝ² ⊕ blocks` when each coordinate of the family of
cut-offs is. -/
theorem saQJVB_T_isScSmooth_of
    (h : ∀ l, IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
      (famMap fun p => cutF p l)) :
    IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
      (famMap fun p => saQJVB_TSc δ h0 hmono (cutF p)) := by
  have hc : IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
      (fun x => saQJVB_constSc δ h0 hmono (A := A) 0 x.2) :=
    IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _)
      ((saQJVB_constSc δ h0 hmono).isScSmooth (isScDomain_univ _))
      ((ScBanach.prodSndOp _ _).isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)
  have hr := saQJVB_isScSmooth_pi (F := fun _ : Fin (Module.finrank ℝ E) => Zs δ h0 hmono 3)
    (isScDomain_univ _) h
  exact IsScSmooth.congr (isScDomain_univ _) (fun _ _ => rfl) (hc.scPair (isScDomain_univ _) hr)

/-- **`(p, v) ↦ D_p v` is sc-smooth** on `ℝ² ⊕ blocks` when each coordinate of the family of
cut-offs is. -/
theorem saQJVB_D_isScSmooth_of
    (h : ∀ l, IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
      (famMap fun p => cutF p l)) :
    IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
      (famMap fun p => saQJVB_DSc δ h0 hmono (cutF p)) := by
  let f : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) →
      (saQJVB_PB δ h0 hmono (A := A)) 0 → (Zs δ h0 hmono 2) 0 :=
    Sum.elim (fun l x => dtZ δ h0 hmono 2 0 (famMap (fun p => cutF p l) x))
      (fun l x => dsZ δ h0 hmono 2 0 (famMap (fun p => cutF p l) x))
  have hf : ∀ i, IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0)) (f i) := by
    rintro (l | l)
    · exact IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _)
        ((dtZ δ h0 hmono 2).isScSmooth (isScDomain_univ _)) (h l) (mapsTo_univ _ _)
    · exact IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _)
        ((dsZ δ h0 hmono 2).isScSmooth (isScDomain_univ _)) (h l) (mapsTo_univ _ _)
  have hr := saQJVB_isScSmooth_pi
    (F := fun _ : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) => Zs δ h0 hmono 2)
    (isScDomain_univ _) hf
  refine IsScSmooth.congr (isScDomain_univ _) (fun x _ => ?_) hr
  funext i
  rcases i with l | l <;> rfl

end TD

/-! ## 5. The two halves -/

section Halves

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

/-- The `x` cut-off gluings of the neck blocks, with the standard cut-off, as a family. -/
abbrev saQJVB_cutXF (p : ℝ × ℝ) (l : Fin (Module.finrank ℝ E)) :
    ScOperator (blocks A δ h0 hmono) (Zs δ h0 hmono 3) :=
  saQJVB_cutXSc δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l p

/-- The `y` cut-off gluings of the neck blocks, with the standard cut-off, as a family. -/
abbrev saQJVB_cutYF (p : ℝ × ℝ) (l : Fin (Module.finrank ℝ E)) :
    ScOperator (blocks A δ h0 hmono) (Zs δ h0 hmono 3) :=
  saQJVB_cutYSc δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l p

/-- On level `m`, `T_p` with the `x` gluing is `saQJV_T … (saQJV_cutX … m A R ϑ)`. -/
theorem saQJVB_TSc_lvlX (p : ℝ × ℝ) (m : ℕ) :
    saQJVB_TSc δ h0 hmono (saQJVB_cutXF δ h0 hmono A p) m =
      saQJV_T δ h0 hmono m (saQJV_cutX δ h0 hmono m A p.1 p.2) := rfl

/-- On level `m`, `D_p` with the `x` gluing is `saQJV_D … (saQJV_cutX … m A R ϑ)`. -/
theorem saQJVB_DSc_lvlX (p : ℝ × ℝ) (m : ℕ) :
    saQJVB_DSc δ h0 hmono (saQJVB_cutXF δ h0 hmono A p) m =
      saQJV_D δ h0 hmono m (saQJV_cutX δ h0 hmono m A p.1 p.2) := rfl

/-- On level `m`, `T_p` with the `y` gluing is `saQJV_T … (saQJV_cutY … m A R ϑ)`. -/
theorem saQJVB_TSc_lvlY (p : ℝ × ℝ) (m : ℕ) :
    saQJVB_TSc δ h0 hmono (saQJVB_cutYF δ h0 hmono A p) m =
      saQJV_T δ h0 hmono m (saQJV_cutY δ h0 hmono m A p.1 p.2) := rfl

/-- On level `m`, `D_p` with the `y` gluing is `saQJV_D … (saQJV_cutY … m A R ϑ)`. -/
theorem saQJVB_DSc_lvlY (p : ℝ × ℝ) (m : ℕ) :
    saQJVB_DSc δ h0 hmono (saQJVB_cutYF δ h0 hmono A p) m =
      saQJV_D δ h0 hmono m (saQJV_cutY δ h0 hmono m A p.1 p.2) := rfl

/-- **On the `x` half, `(R, ϑ, v) ↦ T_a v` and `(R, ϑ, v) ↦ D_a v` are sc-smooth** on
`ℝ² ⊕ blocks`. -/
theorem saQJVB_TD_isScSmoothX :
    IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
        (famMap fun p => saQJVB_TSc δ h0 hmono (saQJVB_cutXF δ h0 hmono A p)) ∧
      IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
        (famMap fun p => saQJVB_DSc δ h0 hmono (saQJVB_cutXF δ h0 hmono A p)) :=
  ⟨saQJVB_T_isScSmooth_of _ fun l =>
      saQJVB_cutX_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l,
    saQJVB_D_isScSmooth_of _ fun l =>
      saQJVB_cutX_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l⟩

/-- **The same on the `y` half.** -/
theorem saQJVB_TD_isScSmoothY :
    IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
        (famMap fun p => saQJVB_TSc δ h0 hmono (saQJVB_cutYF δ h0 hmono A p)) ∧
      IsScSmooth (univ : Set ((saQJVB_PB δ h0 hmono (A := A)) 0))
        (famMap fun p => saQJVB_DSc δ h0 hmono (saQJVB_cutYF δ h0 hmono A p)) :=
  ⟨saQJVB_T_isScSmooth_of _ fun l =>
      saQJVB_cutY_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l,
    saQJVB_D_isScSmooth_of _ fun l =>
      saQJVB_cutY_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l⟩

end Halves

end GWMemoir
