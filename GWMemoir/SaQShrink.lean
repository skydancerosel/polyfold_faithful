import GWMemoir.SaQUnif
import GWMemoir.SaCoreShrink

/-!
# The family of the shrunken disks on `O'_q`, target `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(pp. 70–74), at the constant map `u ≡ q` from two spheres joined at a node into a
finite-dimensional manifold `Q`, read in the chart at `q` (`GWMemoir.SaQFam`).

Shrinking the disks at the node by `h ≥ 0` changes the gluing parameter to `a' = α_h(a)`
(Lemma 3.14) and leaves the section unchanged (Lemma 3.17 on all of `H^{3,δ₀}_c`); this is the
family `saShUnif` of `GWMemoir.SaCoreShrink` for `Q = E`.  The change of parameters
`(a, v) ↦ (α_h(a), v)` keeps the section `v`, so it keeps the condition `‖v‖ < r_q / (K + 1)`
of `O_q`, and the construction carries over to the points whose sections stay in the chart at
`q`.

* `saQShCoreSet`, `saQSh_isScRetract`: the set `O'_q` of the points of the core `O'` of the
  shrunken disks (`saShSplicing`) with `‖v‖ < r_q / (K + 1)`, an sc-smooth retract.
* `saQFwd`, `saQBwd`: `(a, v) ↦ (α_h(a), v)` from `{p ∈ O_q : |a| < saCε h}` onto `O'_q`, and
  its inverse `(a', v) ↦ (A_h(a'), v)`.
* **`saQFwd_isScDiffeoOn`**: `saQFwd` is an sc-diffeomorphism from `{|a| < saCε h}` onto
  `O'_q`.
* `saQFwd_ne`: for `h > 0` and `a ≠ 0`, the change of parameter moves `a`.
* **`saQShUnif`**: the uniformizer `{1} ⋉ O'_q → saQCat`, `(a', v) ↦ ⊕_{A_h(a')} exp_u(η_v)`
  into `Q`; fully faithful and injective on objects.

## Reading

As for `Q = E` (`GWMemoir.SaCoreShrink`), the object over `(a', v)` is taken, in its
isomorphism class, as the representative `⊕_{A_h(a')} exp_u(η_v)` on `S_{A_h(a')}`; the
complex structure on `S'_{a'}` is not formalized.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck Trans257

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The set `O'_q` -/

section Core

variable (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h : ℝ} (hh : 0 ≤ h)

/-- **The set `O'_q`**: the points of the core `O'` of the shrunken disks whose blocks lie in
the ball `‖v‖ < r_q / (K + 1)`. -/
def saQShCoreSet :
    Set (((ScBanach.const ℂ).prod (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) 0) :=
  (saShSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh).core ∩
    saQBall q J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **`O'_q` is an sc-smooth retract** (Proposition 2.3.1 (1)). -/
theorem saQSh_isScRetract :
    IsScRetract ((ScBanach.const ℂ).prod (secScN J hsm G δ h0 hmono hA hδ hδ0 hG))
      (univ ×ˢ univ) (saQShCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh) :=
  proposition_2_3_1_one (saShSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh).isScRetract_core
    (isOpen_saQBall q J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- The point `(0, 0)` of `O'_q`. -/
def saQShCore0 : saQShCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh :=
  ⟨0, (saShCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh).2, by
    change ‖(0 : ((ScBanach.const ℂ).prod (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) 0).2‖ <
      saQRad (E := E) q
    rw [Prod.snd_zero, norm_zero]
    exact saQRad_pos (E := E) q⟩

/-- **`O'_q` as an M-polyfold** (one chart, on `ULift`). -/
abbrev saQShPoly : MPolyfold (ULift.{1} (saQShCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh)) :=
  saUPolyR (saQSh_isScRetract q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh)
    (saQShCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh)

/-- The domain `{p ∈ O_q : |a| < saCε h}` of the change of parameters. -/
def saQFwdDom : Set (ULift.{1} (saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) :=
  {x | ‖x.down.1.1‖ < saCε hG h}

end Core

/-! ## 2. The change of parameters -/

section Trans

variable {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h : ℝ} {hh : 0 ≤ h}

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "OSQ" => saQShCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh
local notation "FD" => saQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ (h := h)

lemma isOpen_saQFwdDom : IsOpen FD :=
  isOpen_lt (continuous_norm.comp (continuous_fst.comp (continuous_subtype_val.comp
    continuous_uliftDown))) continuous_const

open scoped Classical in
variable (hh) in
/-- **The change of parameters** `(a, v) ↦ (α_h(a), v)` from `{|a| < saCε h}` to `O'_q` (with
the value `(0, 0)` elsewhere); it keeps `v`, hence the condition of the ball. -/
def saQFwd (x : ULift.{1} OQ) : ULift.{1} OSQ :=
  if hx : ‖x.down.1.1‖ < saCε hG h then
    ULift.up ⟨saTr SE h x.down.1, saTr_mem x.down.2.1 hx, x.down.2.2⟩
  else ULift.up (saQShCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh)

variable (hh) in
/-- **The inverse change of parameters** `(a', v) ↦ (A_h(a'), v)` from `O'_q` to `O_q`. -/
def saQBwd (y : ULift.{1} OSQ) : ULift.{1} OQ :=
  ULift.up ⟨saBwdA h SE y.down.1, (saBwdA_mem y.down.2.1).1, y.down.2.2⟩

lemma saQFwd_of_mem {x : ULift.{1} OQ} (hx : ‖x.down.1.1‖ < saCε hG h) :
    (saQFwd hh x).down.1 = saTr SE h x.down.1 := by
  simp only [saQFwd, dif_pos hx]

lemma saQBwd_mem (y : ULift.{1} OSQ) : saQBwd hh y ∈ FD := (saBwdA_mem y.down.2.1).2

lemma saQBwd_saQFwd {x : ULift.{1} OQ} (hx : x ∈ FD) : saQBwd hh (saQFwd hh x) = x := by
  refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ ?_))
  · change h257_A h (saQFwd hh x).down.1.1 = x.down.1.1
    rw [saQFwd_of_mem hx]
    exact saC_A_α hG hh hx
  · change (saQFwd hh x).down.1.2 = x.down.1.2
    rw [saQFwd_of_mem hx]
    rfl

lemma saQFwd_saQBwd (y : ULift.{1} OSQ) : saQFwd hh (saQBwd hh y) = y := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [saQFwd_of_mem (saQBwd_mem y)]
  exact Prod.ext (saC_α_A hG hh y.down.2.1.1) rfl

lemma saQBwd_injective : Injective (saQBwd (q := q) (J := J) (hsm := hsm) (G := G) (h0 := h0)
    (hmono := hmono) (hA := hA) (hδ := hδ) (hδ0 := hδ0) (hG := hG) (hβ := hβ) hh) :=
  fun y y' e => by
  rw [← saQFwd_saQBwd y, ← saQFwd_saQBwd y', e]

theorem saQFwd_image : saQFwd hh '' FD = (univ : Set (ULift.{1} OSQ)) :=
  eq_univ_of_forall fun y => ⟨saQBwd hh y, saQBwd_mem y, saQFwd_saQBwd y⟩

theorem saQBwd_image : saQBwd hh '' univ = FD := by
  refine Subset.antisymm ?_ fun x hx => ⟨saQFwd hh x, mem_univ _, saQBwd_saQFwd hx⟩
  rintro _ ⟨y, -, rfl⟩
  exact saQBwd_mem y

/-- **The change of parameters is an sc-diffeomorphism** from `{p ∈ O_q : |a| < saCε h}` onto
`O'_q`, with inverse `(a', v) ↦ (A_h(a'), v)` (Lemmas 3.16 and 3.17 (4)). -/
theorem saQFwd_isScDiffeoOn :
    (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (saQShPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh) (saQFwd hh) (saQBwd hh) (FD)
      univ := by
  refine ⟨?_, ?_, mapsTo_univ _ _, fun y _ => saQBwd_mem y, fun x hx => saQBwd_saQFwd hx,
    fun y _ => saQFwd_saQBwd y⟩
  · refine saC_isScSmoothOn_retract _ _ _ _ isOpen_saQFwdDom
      (isScDomain_famDom (X := SE) (h257_isOpen_ball (h := h)))
      (sa_isScSmooth_transition (J := J) (hsm := hsm) (G := G) (hA := hA) (hδ := hδ)
        (hδ0 := hδ0) (hG := hG) (hh := hh)) (fun x hx => ?_) fun x hx => saQFwd_of_mem hx
    exact (hx : ‖x.down.1.1‖ < _).trans_le (saCε_le_ρ hG)
  · exact saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
      (saBwdA_isScSmooth hh SE) (fun _ _ => mem_univ _) fun _ _ => rfl

/-- **The transition moves the parameter**: for `h > 0` and `a ≠ 0`, `α_h(a) ≠ a`. -/
theorem saQFwd_ne (hh0 : 0 < h) {x : ULift.{1} OQ} (hx : x ∈ FD)
    (ha : x.down.1.1 ≠ 0) : (saQFwd hh x).down.1.1 ≠ x.down.1.1 := by
  rw [saQFwd_of_mem hx]
  intro e
  have hl := h257_len_α (h257_ok_of_le hh ((hx : ‖x.down.1.1‖ < _).le.trans
    (saCε_le_ρ hG))) ha
  change glLength (h257_α h x.down.1.1) = _ at hl
  change h257_α h x.down.1.1 = x.down.1.1 at e
  rw [e] at hl
  linarith

end Trans

/-! ## 3. The uniformizer of the shrunken disks -/

section Unif

variable {om : SymplecticForm E Q} {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {h : ℝ} (hh : 0 ≤ h)

local notation "OSQ" => saQShCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh
local notation "CQ" => saQCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

/-- The functor `{1} ⋉ O'_q → C`, `(a', v) ↦ ⊕_{A_h(a')} exp_u(η_v)` into `Q`. -/
def saQShFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} OSQ) _ trivAct) (CQ).toGroupoidStr :=
  letI := trivAct (Q := OSQ)
  { obj := fun x => saQObjC h1 (saQBwd hh x).down
    mor := fun p => (CQ).toGroupoidStr.unit (saQObjC h1 (saQBwd hh p.2).down)
    src_mor := fun _ => (CQ).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (CQ).toGroupoidStr.tgt_unit _
    mor_comp := fun x y e => by
      have e' : x.2 = y.2 := e
      change (CQ).toGroupoidStr.unit (saQObjC h1 (saQBwd hh y.2).down) =
        (CQ).toGroupoidStr.comp ((CQ).toGroupoidStr.unit (saQObjC h1 (saQBwd hh x.2).down))
          ((CQ).toGroupoidStr.unit (saQObjC h1 (saQBwd hh y.2).down))
      rw [e']
      exact ((CQ).toGroupoidStr.unit_comp_of_eq ((CQ).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

lemma saQShObj_injective {x x' : ULift.{1} OSQ}
    (e : saQObjC (om := om) h1 (saQBwd hh x).down = saQObjC h1 (saQBwd hh x').down) : x = x' :=
  saQBwd_injective (hh := hh) (ULift.ext _ _ (saQObjC_injective h1 e))

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer of the shrunken disks** on `O'_q` (Definition 3.9 for the disk
structure `D.shrink h`, target `Q`): `G = {1}`, `Ψ'(a', v) = ⊕_{A_h(a')} exp_u(η_v)`; fully
faithful and injective on objects. -/
def saQShUnif : (CQ).Uniformizer where
  O := ULift.{1} OSQ
  P := saQShPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (saQShPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh).isScSmoothMap_id
  functor := saQShFunctor hh
  injective_obj x x' e := saQShObj_injective hh e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := saQShObj_injective hh
      (hs.symm.trans ((saQCat_src_eq_tgt h1 φ).trans ht))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (CQ).toGroupoidStr.unit (saQObjC h1 (saQBwd hh x).down) = φ
    rw [saQCat_mor_eq_unit h1 φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem saQShUnif_obj (x : ULift.{1} OSQ) :
    (saQShUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh).obj x =
      saQObjC h1 (saQBwd hh x).down := rfl

end Unif

end GWMemoir
