import GWMemoir.SaDiskLowCore
import GWMemoir.SaDiskLowHInv

/-!
# The family of the disks shrunk by less than 1, on its full set `O''`, for every `h_x + h_y > 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(pp. 69–74), Theorem 2.49 (p. 50) and Theorem 2.57 (p. 58), at the constant map `u ≡ q` from
two spheres joined at a node, on `H^{3,δ₀}_c` (`secScN`).

This is `GWMemoir.SaDiskLowCore` without the condition `h_x + h_y ≥ 1`: the inverse change of
parameters is the one of `GWMemoir.SaDiskLowHInv`, read through the disks shrunk by
`H = h_x + h_y` with the weighted reading.  The projection `sdlProj` and the parameter discs are
those of `GWMemoir.SaDiskLowCore`.

* **`sdlwSplicing`**: the splicing of `D''` over `{|a''| < sdgε2}`, an sc-smooth splicing of
  `H^{3,δ₀}_c`; **`sdlw_core_iff`**: for `a'' ≠ 0` its core is `SaKLow`.
* `sdlwFwd`, `sdlwBwd`: `(a, v) ↦ (α_h(a), η'(a, v))` from `{q ∈ O : |a| < sdgεF, |α_h(a)| < ρ}`
  onto the core `O''`, and `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` back;
  **`sdlwFwd_isScDiffeoOn`**: an sc-diffeomorphism.
* **`sdlwUnif`**: the uniformizer `{1} ⋉ O'' → saUCat`, `(a'', v') ↦ ⊕_{A_h(a'')} exp_u(η_ζ)`.
* `sdlwFwd_ne`: for `a ≠ 0` the change of parameters moves `a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Polyfold.GroupoidalCategory Neck Trans257

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The splicing of the disks `D''` -/

section Splice

variable (J : AlmostComplexStructure E E) {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG

include hx0 hy0 in
/-- **The splicing of the disks `D''`** on `H^{3,δ₀}_c`, over `{|a''| < sdgε2}`. -/
def sdlwSplicing : ScSplicing (ScBanach.const ℂ) SE univ where
  V := {b | ‖b‖ < sdgε2 hG hx hy}
  proj := sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
  relOpen := ⟨isPartialQuadrant_univ _, {b | ‖b‖ < sdgε2 hG hx hy},
    isOpen_lt continuous_norm continuous_const, (inter_univ _).symm⟩
  idem b hb := sdlProj_idem J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
    ((hb : ‖b‖ < _).trans_le (sdgε2_le_rho hG))
  isScSmooth := by
    have e : {b : (ScBanach.const ℂ) 0 | ‖b‖ < sdgε2 hG hx hy} ×ˢ (univ : Set (SE 0)) =
        linFamU SE (sdgε2 hG hx hy) := by
      ext p; simp [linFamU]
    rw [e]
    exact (sdlProj_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ).of_subset
      isScDomain_linFamU fun p hp => (hp : ‖p.1‖ < _).trans_le (sdgε2_le_rho hG)

/-- **The core of the splicing of `D''`** is the core `SaKLow` of `GWMemoir.SaDiskLowSec` over
`a'' ≠ 0`. -/
theorem sdlw_core_iff {b : ℂ} (hb0 : b ≠ 0) (v : SE 0) :
    (b, v) ∈ (sdlwSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ).core ↔
      ‖b‖ < sdgε2 hG hx hy ∧ SaKLow A δ h0 hmono hx0 hy0 hβ b v.1 := by
  change (‖b‖ < sdgε2 hG hx hy ∧ sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ b v = v) ↔ _
  refine and_congr_right fun hb => ?_
  exact sdlProj_eq_self_iff J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hb0
    (hb.trans_le (sdgε2_le_rho hG)) v

/-- Over `a'' = 0` the core of `D''` is all of `H^{3,δ₀}_c`. -/
theorem sdlw_core_zero (v : SE 0) :
    ((0 : ℂ), v) ∈ (sdlwSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ).core :=
  ⟨show ‖(0 : ℂ)‖ < sdgε2 hG hx hy by simpa using sdlε2_pos hG hx0 hy0,
    sdlProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ v⟩

end Splice

/-! ## 2. The change of parameters -/

section Trans

variable {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {hx hy : ℝ} {hx0 : 0 < hx} {hy0 : 0 < hy} {β : ℝ → ℝ} {hβ : IsCutoff β}

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "OG" =>
  ScSplicing.core (sdlwSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)
local notation "TR" => sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
local notation "TR2" => sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ

local notation "FD" => sdlFwdDom J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0

lemma sdlwTr_mem {p : ((ScBanach.const ℂ).prod SE) 0}
    (hp : p ∈ (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core)
    (ha : ‖p.1‖ < sdgεF hG hx hy) (hκ : ‖sdgκ hx hy p.1‖ < sdgRho hG hx hy) : TR p ∈ OG := by
  refine ⟨show ‖sdgκ hx hy p.1‖ < sdgε2 hG hx hy from lt_min
    (h257_norm_α_lt (sdl_h hx0 hy0) (sdlεF_pos hG hx0 hy0) (sdgεF_le_ρ hG) ha) hκ, ?_⟩
  obtain ⟨a, v⟩ := p
  by_cases ha0 : a = 0
  · subst ha0
    change sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (TR (0, v)).1 (TR (0, v)).2 =
      (TR (0, v)).2
    rw [sdl_tr_zero]
    exact sdlProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ v
  · exact (sdlProj_eq_self_iff J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
      (sdl_mem_κ hG hx0 hy0 ha0 (ha.trans_le (sdgεF_le_rho hG))).1 hκ _).2
      (sdl_tr_core J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0
        (ha.trans_le (sdgεF_le_rho hG)) v)

lemma sdlwTr2_mem {p : ((ScBanach.const ℂ).prod SE) 0} (hp : p ∈ OG) :
    TR2 p ∈ (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core ∧
      ‖(TR2 p).1‖ < sdgεF hG hx hy ∧ ‖sdgκ hx hy (TR2 p).1‖ < sdgRho hG hx hy := by
  obtain ⟨b, v⟩ := p
  have hb : ‖b‖ < sdgε2 hG hx hy := hp.1
  have hn := sdl_norm_A hG hx0 hy0 hb
  have e : sdgκ hx hy (TR2 (b, v)).1 = b := sdl_κ_A hG hx0 hy0 hb
  refine ⟨⟨hn.trans_le (sdgεF_le_a1 hG), ?_⟩, hn, by rw [e]; exact hb.trans_le (sdgε2_le_rho hG)⟩
  by_cases hb0 : b = 0
  · subst hb0
    change saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ (TR2 (0, v)).1 (TR2 (0, v)).2 = (TR2 (0, v)).2
    rw [sdlw_tr2_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ]
    exact saProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG hβ v
  · have hA0 : h257_A ((hx + hy) / 2) b ≠ 0 := h257_A_ne (sdl_h hx0 hy0) hb0
    exact (saProj_eq_self_iff_saK J hsm G δ h0 hmono hA hδ hδ0 hG hβ hA0
      (hn.trans_le (sdgεF_le_a1 hG)) _).2
      (sdlw_tr2_core J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hb0
        (by rw [sdgRho_comm]; exact hb.trans_le (sdgε2_le_rho hG))
        (hn.trans_le (sdgεF_le_H hG)) v)

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) in
/-- The point `(0, 0)` of the core of `D''`. -/
def sdlwCore0 : OG := ⟨0, sdlw_core_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ 0⟩

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) in
/-- **The core of `D''` as an M-polyfold** (one chart, on `ULift`). -/
abbrev sdlwPoly : MPolyfold (ULift.{1} OG) :=
  saUPolyR (sdlwSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ).isScRetract_core
    (sdlwCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)

open scoped Classical in
variable (J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) in
/-- **The change of parameters** `(a, v) ↦ (α_h(a), η'(a, v))` from `sdlFwdDom` to `O''` (with
the value `(0, 0)` elsewhere). -/
def sdlwFwd (x : ULift.{1} OO) : ULift.{1} OG :=
  if hc : ‖x.down.1.1‖ < sdgεF hG hx hy ∧ ‖sdgκ hx hy x.down.1.1‖ < sdgRho hG hx hy then
    ULift.up ⟨TR x.down.1, sdlwTr_mem x.down.2 hc.1 hc.2⟩
  else ULift.up (sdlwCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) in
/-- **The inverse change of parameters** `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` from `O''` to
`O`. -/
def sdlwBwd (y : ULift.{1} OG) : ULift.{1} OO :=
  ULift.up ⟨TR2 y.down.1, (sdlwTr2_mem y.down.2).1⟩

local notation "FW" => sdlwFwd J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
local notation "BW" => sdlwBwd J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ

lemma sdlwFwd_of_mem {x : ULift.{1} OO} (hxD : x ∈ FD) : (FW x).down.1 = TR x.down.1 := by
  simp only [sdlwFwd]
  rw [dif_pos (show ‖x.down.1.1‖ < sdgεF hG hx hy ∧
    ‖sdgκ hx hy x.down.1.1‖ < sdgRho hG hx hy from hxD)]

lemma sdlwBwd_mem (y : ULift.{1} OG) : BW y ∈ FD :=
  ⟨(sdlwTr2_mem y.down.2).2.1, (sdlwTr2_mem y.down.2).2.2⟩

lemma sdlwBwd_sdlwFwd {x : ULift.{1} OO} (hxD : x ∈ FD) : BW (FW x) = x := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  change TR2 (FW x).down.1 = x.down.1
  rw [sdlwFwd_of_mem hxD]
  have hK := x.down.2
  set p := x.down.1 with hpd
  by_cases ha0 : p.1 = 0
  · have e : p = (0, p.2) := Prod.ext ha0 rfl
    rw [e, sdl_tr_zero, sdlw_tr2_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ]
  · exact sdlw_tr2_tr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0
      (hxD.1.trans_le (sdgεF_le_rho hG)) (by rw [sdgRho_comm]; exact hxD.2)
      (hxD.1.trans_le (sdgεF_le_H hG)) p.2
      ((saProj_eq_self_iff_saK J hsm G δ h0 hmono hA hδ hδ0 hG hβ ha0 hK.1 p.2).1 hK.2)

lemma sdlwFwd_sdlwBwd (y : ULift.{1} OG) : FW (BW y) = y := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [sdlwFwd_of_mem (sdlwBwd_mem y)]
  change TR (TR2 y.down.1) = y.down.1
  have hK := y.down.2
  set p := y.down.1 with hpd
  by_cases hb0 : p.1 = 0
  · have e : p = (0, p.2) := Prod.ext hb0 rfl
    rw [e, sdlw_tr2_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ, sdl_tr_zero]
  · have hc := (sdlw_core_iff J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hb0 p.2).1 hK
    have hn := sdl_norm_A hG hx0 hy0 hc.1
    exact sdlw_tr_tr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hb0
      (by rw [sdgRho_comm]; exact hc.1.trans_le (sdgε2_le_rho hG))
      (hn.trans_le (sdgεF_le_rho hG)) (hn.trans_le (sdgεF_le_H hG)) p.2 hc.2

lemma sdlwBwd_injective : Injective BW := fun y y' e => by
  rw [← sdlwFwd_sdlwBwd y, ← sdlwFwd_sdlwBwd y', e]

theorem sdlwFwd_image : FW '' FD = (univ : Set (ULift.{1} OG)) :=
  eq_univ_of_forall fun y => ⟨BW y, sdlwBwd_mem y, sdlwFwd_sdlwBwd y⟩

theorem sdlwBwd_image : BW '' univ = FD := by
  refine Subset.antisymm ?_ fun x hxD => ⟨FW x, mem_univ _, sdlwBwd_sdlwFwd hxD⟩
  rintro _ ⟨y, -, rfl⟩
  exact sdlwBwd_mem y

/-- **The change of parameters is an sc-diffeomorphism** from `sdlFwdDom ⊂ O` onto the core
`O''` of the disks `D''`, with inverse `(a'', v') ↦ (A_h(a''), ζ(a'', v'))`: Theorem 2.57 for
the change of disks and for the change back. -/
theorem sdlwFwd_isScDiffeoOn :
    (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (sdlwPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) FW BW FD univ := by
  refine ⟨?_, ?_, mapsTo_univ _ _, fun y _ => sdlwBwd_mem y, fun x hxD => sdlwBwd_sdlwFwd hxD,
    fun y _ => sdlwFwd_sdlwBwd y⟩
  · refine saC_isScSmoothOn_retract _ _ _ _ isOpen_sdlFwdDom isScDomain_linFamU
      (sdl_isScSmooth_tr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) (fun x hxD => ?_)
      fun x hxD => sdlwFwd_of_mem hxD
    exact (hxD.1.trans_le (sdgεF_le_rho hG) : _)
  · refine saC_isScSmoothOn_retract _ _ _ _ isOpen_univ isScDomain_linFamU
      (sdlw_isScSmooth_tr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) (fun y _ => ?_)
      fun _ _ => rfl
    change ‖y.down.1.1‖ < sdgRho hG hy hx
    rw [sdgRho_comm]
    exact y.down.2.1.trans_le (sdgε2_le_rho hG)

/-- **The transition moves the parameter**: for `a ≠ 0`, `α_h(a) ≠ a`. -/
theorem sdlwFwd_ne {x : ULift.{1} OO} (hxD : x ∈ FD) (ha : x.down.1.1 ≠ 0) :
    (FW x).down.1.1 ≠ x.down.1.1 := by
  rw [sdlwFwd_of_mem hxD]
  intro e
  have hlen := sdl_len hG hx0 hy0 ha (hxD.1.trans_le (sdgεF_le_rho hG))
  change sdgκ hx hy x.down.1.1 = x.down.1.1 at e
  rw [e] at hlen
  linarith

end Trans

/-! ## 3. The uniformizer of the disks with unequal scalings -/

section Unif

variable {om : SymplecticForm E E} {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {hx hy : ℝ} (hx0 : 0 < hx)
  (hy0 : 0 < hy)

local notation "OG" =>
  ScSplicing.core (sdlwSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)
local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "BW" => sdlwBwd J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ

/-- The functor `{1} ⋉ O'' → C`, `(a'', v') ↦ ⊕_{A_h(a'')} exp_u(η_ζ)`. -/
def sdlwFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} OG) _ trivAct) (CC).toGroupoidStr :=
  letI := trivAct (Q := OG)
  { obj := fun x => saUObjC h1 (BW x).down
    mor := fun p => (CC).toGroupoidStr.unit (saUObjC h1 (BW p.2).down)
    src_mor := fun _ => (CC).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (CC).toGroupoidStr.tgt_unit _
    mor_comp := fun x y e => by
      have e' : x.2 = y.2 := e
      change (CC).toGroupoidStr.unit (saUObjC h1 (BW y.2).down) =
        (CC).toGroupoidStr.comp
          ((CC).toGroupoidStr.unit (saUObjC h1 (BW x.2).down))
          ((CC).toGroupoidStr.unit (saUObjC h1 (BW y.2).down))
      rw [e']
      exact ((CC).toGroupoidStr.unit_comp_of_eq ((CC).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

lemma sdlwObj_injective {x x' : ULift.{1} OG}
    (e : saUObjC (om := om) h1 (BW x).down = saUObjC h1 (BW x').down) : x = x' :=
  sdlwBwd_injective (ULift.ext _ _ (saUObjC_injective h1 e))

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer of the disks with unequal scalings** on the full set `O''` (Definition 3.9
for the disk structure `D''`): `G = {1}`, `Ψ''(a'', v') = ⊕_{A_h(a'')} exp_u(η_{ζ(a'', v')})`;
fully faithful and injective on objects. -/
def sdlwUnif : (CC).Uniformizer where
  O := ULift.{1} OG
  P := sdlwPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (sdlwPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ).isScSmoothMap_id
  functor := sdlwFunctor hx0 hy0
  injective_obj x x' e := sdlwObj_injective hx0 hy0 e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := sdlwObj_injective hx0 hy0
      (hs.symm.trans ((saUCat_src_eq_tgt h1 φ).trans ht))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (CC).toGroupoidStr.unit (saUObjC h1 (BW x).down) = φ
    rw [saUCat_mor_eq_unit h1 φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem sdlwUnif_obj (x : ULift.{1} OG) :
    (sdlwUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0).obj x =
      saUObjC h1 (BW x).down := rfl

end Unif

end GWMemoir
