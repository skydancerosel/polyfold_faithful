import GWMemoir.SaQShrink
import GWMemoir.SaCoreRot

/-!
# The family of the scaled and rotated disks on `O''_q`, target `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(pp. 70–74), at the constant map `u ≡ q` from two spheres joined at a node into a
finite-dimensional manifold `Q`, read in the chart at `q` (`GWMemoir.SaQFam`).

The disk structure `D'' = D.shrinkRot h θ_x θ_y` (`GWMemoir.SaDiskRot`) changes the gluing
parameter to `a'' = κ(a) = e^{-2πi(θ_y - θ_x)} α_h(a)` and leaves the section unchanged; this is
the family `saSRUnif` of `GWMemoir.SaCoreRot` for `Q = E`.  The change of parameters
`(a, v) ↦ (κ(a), v)` keeps `v`, so it keeps the condition `‖v‖ < r_q / (K + 1)` of `O_q`.

* `saQSRCoreSet`, `saQSR_isScRetract`: the set `O''_q` of the points of the core `O''` of
  `saSRSplicing` with `‖v‖ < r_q / (K + 1)`, an sc-smooth retract.
* `saQSRFwd`, `saQSRBwd`: `(a, v) ↦ (κ(a), v)` from `{p ∈ O_q : |a| < saCε h}` onto `O''_q`,
  and its inverse `(a'', v) ↦ (κ⁻¹(a''), v)`.
* **`saQSRFwd_isScDiffeoOn`**: `saQSRFwd` is an sc-diffeomorphism from `{|a| < saCε h}` onto
  `O''_q`.
* `saQSRFwd_ne`, `saQSRFwd_ne_shrink`: for `a ≠ 0` the change of parameter moves `a` when
  `h > 0` or `θ_y - θ_x ∉ ℤ`, and for `θ_y - θ_x ∉ ℤ` it is not the one of any shrinking.
* **`saQSRUnif`**: the uniformizer `{1} ⋉ O''_q → saQCat`,
  `(a'', v) ↦ ⊕_{κ⁻¹(a'')} exp_u(η_v)` into `Q`; fully faithful and injective on objects.

## Reading

As for `Q = E` (`GWMemoir.SaCoreRot`), the object over `(a'', v)` is taken, in its
isomorphism class, as the representative `⊕_{κ⁻¹(a'')} exp_u(η_v)` on `S_{κ⁻¹(a'')}`.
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

/-! ## 1. The set `O''_q` -/

section Core

variable (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h : ℝ} (hh : 0 ≤ h) (θx θy : ℝ)

/-- **The set `O''_q`**: the points of the core `O''` of the scaled and rotated disks whose
blocks lie in
the ball `‖v‖ < r_q / (K + 1)`. -/
def saQSRCoreSet :
    Set (((ScBanach.const ℂ).prod (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) 0) :=
  (saSRSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy).core ∩
    saQBall q J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **`O''_q` is an sc-smooth retract** (Proposition 2.3.1 (1)). -/
theorem saQSR_isScRetract :
    IsScRetract ((ScBanach.const ℂ).prod (secScN J hsm G δ h0 hmono hA hδ hδ0 hG))
      (univ ×ˢ univ) (saQSRCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy) :=
  proposition_2_3_1_one (saSRSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy).isScRetract_core
    (isOpen_saQBall q J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- The point `(0, 0)` of `O''_q`. -/
def saQSRCore0 : saQSRCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy :=
  ⟨0, (saSRCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy).2, by
    change ‖(0 : ((ScBanach.const ℂ).prod (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) 0).2‖ <
      saQRad (E := E) q
    rw [Prod.snd_zero, norm_zero]
    exact saQRad_pos (E := E) q⟩

/-- **`O''_q` as an M-polyfold** (one chart, on `ULift`). -/
abbrev saQSRPoly :
    MPolyfold (ULift.{1} (saQSRCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy)) :=
  saUPolyR (saQSR_isScRetract q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy)
    (saQSRCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy)

end Core

/-! ## 2. The change of parameters -/

section Trans

variable {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h : ℝ} {hh : 0 ≤ h} {θx θy : ℝ}

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "ORQ" => saQSRCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy
local notation "FD" => saQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ (h := h)

open scoped Classical in
variable (hh θx θy) in
/-- **The change of parameters** `(a, v) ↦ (κ(a), v)` from `{|a| < saCε h}` to `O''_q` (with
the value `(0, 0)` elsewhere); it keeps `v`, hence the condition of the ball. -/
def saQSRFwd (x : ULift.{1} OQ) : ULift.{1} ORQ :=
  if hx : ‖x.down.1.1‖ < saCε hG h then
    ULift.up ⟨saSRTr SE h (θy - θx) x.down.1, saSRTr_mem x.down.2.1 hx, x.down.2.2⟩
  else ULift.up (saQSRCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy)

variable (hh θx θy) in
/-- **The inverse change of parameters** `(a'', v) ↦ (κ⁻¹(a''), v)` from `O''_q` to `O_q`. -/
def saQSRBwd (y : ULift.{1} ORQ) : ULift.{1} OQ :=
  ULift.up ⟨saSRBwdA h (θy - θx) SE y.down.1, (saSRBwdA_mem y.down.2.1).1, y.down.2.2⟩

lemma saQSRFwd_of_mem {x : ULift.{1} OQ} (hx : ‖x.down.1.1‖ < saCε hG h) :
    (saQSRFwd hh θx θy x).down.1 = saSRTr SE h (θy - θx) x.down.1 := by
  simp only [saQSRFwd, dif_pos hx]

lemma saQSRBwd_mem (y : ULift.{1} ORQ) : saQSRBwd hh θx θy y ∈ FD := (saSRBwdA_mem y.down.2.1).2

lemma saQSRBwd_saQSRFwd {x : ULift.{1} OQ} (hx : x ∈ FD) :
    saQSRBwd hh θx θy (saQSRFwd hh θx θy x) = x := by
  refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ ?_))
  · change lemSR_inv h (θy - θx) (saQSRFwd hh θx θy x).down.1.1 = x.down.1.1
    rw [saQSRFwd_of_mem hx]
    exact saSR_inv_κ hG hh θx θy hx
  · change (saQSRFwd hh θx θy x).down.1.2 = x.down.1.2
    rw [saQSRFwd_of_mem hx]
    rfl

lemma saQSRFwd_saQSRBwd (y : ULift.{1} ORQ) : saQSRFwd hh θx θy (saQSRBwd hh θx θy y) = y := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [saQSRFwd_of_mem (saQSRBwd_mem y)]
  exact Prod.ext (saSR_κ_inv hG hh θx θy y.down.2.1.1) rfl

lemma saQSRBwd_injective : Injective (saQSRBwd (q := q) (J := J) (hsm := hsm) (G := G) (h0 := h0)
    (hmono := hmono) (hA := hA) (hδ := hδ) (hδ0 := hδ0) (hG := hG) (hβ := hβ) hh θx θy) :=
  fun y y' e => by
  rw [← saQSRFwd_saQSRBwd y, ← saQSRFwd_saQSRBwd y', e]

theorem saQSRFwd_image : saQSRFwd hh θx θy '' FD = (univ : Set (ULift.{1} ORQ)) :=
  eq_univ_of_forall fun y => ⟨saQSRBwd hh θx θy y, saQSRBwd_mem y, saQSRFwd_saQSRBwd y⟩

theorem saQSRBwd_image : saQSRBwd hh θx θy '' univ = FD := by
  refine Subset.antisymm ?_ fun x hx => ⟨saQSRFwd hh θx θy x, mem_univ _, saQSRBwd_saQSRFwd hx⟩
  rintro _ ⟨y, -, rfl⟩
  exact saQSRBwd_mem y

/-- **The change of parameters is an sc-diffeomorphism** from `{p ∈ O_q : |a| < saCε h}` onto
`O''_q`, with inverse `(a'', v) ↦ (κ⁻¹(a''), v)` (Lemmas 3.16 and 3.17 (4)). -/
theorem saQSRFwd_isScDiffeoOn :
    (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (saQSRPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy) (saQSRFwd hh θx θy)
        (saQSRBwd hh θx θy) (FD)
      univ := by
  refine ⟨?_, ?_, mapsTo_univ _ _, fun y _ => saQSRBwd_mem y, fun x hx => saQSRBwd_saQSRFwd hx,
    fun y _ => saQSRFwd_saQSRBwd y⟩
  · refine saC_isScSmoothOn_retract _ _ _ _ isOpen_saQFwdDom
      (isScDomain_famDom (X := SE) (h257_isOpen_ball (h := h)))
      (saSR_isScSmooth_transition (J := J) (hsm := hsm) (G := G) (hA := hA) (hδ := hδ)
        (hδ0 := hδ0) (hG := hG) (hh := hh) _) (fun x hx => ?_) fun x hx => saQSRFwd_of_mem hx
    exact (hx : ‖x.down.1.1‖ < _).trans_le (saCε_le_ρ hG)
  · exact saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
      (saSRBwdA_isScSmooth hh (θy - θx) SE) (fun _ _ => mem_univ _) fun _ _ => rfl

/-- **The transition moves the parameter**: for `a ≠ 0`, `κ(a) ≠ a` when `h > 0` or
`θ_y - θ_x ∉ ℤ`. -/
theorem saQSRFwd_ne (hne : 0 < h ∨ ∀ k : ℤ, θy - θx ≠ k) {x : ULift.{1} OQ} (hx : x ∈ FD)
    (ha : x.down.1.1 ≠ 0) : (saQSRFwd hh θx θy x).down.1.1 ≠ x.down.1.1 := by
  rw [saQSRFwd_of_mem hx]
  exact lemSR_κ_ne_self hh ha ((hx : ‖x.down.1.1‖ < _).trans_le (saCε_le_ρ hG)) _ hne

/-- **The transition is not a shrinking**: for `θ_y - θ_x ∉ ℤ` and `a ≠ 0`, `κ(a) ≠ α_{h'}(a)`
for every `h' ≥ 0` with `|a| < ρ_{h'}`. -/
theorem saQSRFwd_ne_shrink (hΔ : ∀ k : ℤ, θy - θx ≠ k) {x : ULift.{1} OQ} (hx : x ∈ FD)
    (ha : x.down.1.1 ≠ 0) {h' : ℝ} (hh' : 0 ≤ h') (hρ' : ‖x.down.1.1‖ < h257_ρ h') :
    (saQSRFwd hh θx θy x).down.1.1 ≠ h257_α h' x.down.1.1 := by
  rw [saQSRFwd_of_mem hx]
  exact lemSR_κ_ne_shrink hh ha ((hx : ‖x.down.1.1‖ < _).trans_le (saCε_le_ρ hG)) _ hΔ hh' hρ'

end Trans

/-! ## 3. The uniformizer of the scaled and rotated disks -/

section Unif

variable {om : SymplecticForm E Q} {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {h : ℝ} (hh : 0 ≤ h) (θx θy : ℝ)

local notation "ORQ" => saQSRCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy
local notation "CQ" => saQCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

/-- The functor `{1} ⋉ O''_q → C`, `(a'', v) ↦ ⊕_{κ⁻¹(a'')} exp_u(η_v)` into `Q`. -/
def saQSRFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} ORQ) _ trivAct) (CQ).toGroupoidStr :=
  letI := trivAct (Q := ORQ)
  { obj := fun x => saQObjC h1 (saQSRBwd hh θx θy x).down
    mor := fun p => (CQ).toGroupoidStr.unit (saQObjC h1 (saQSRBwd hh θx θy p.2).down)
    src_mor := fun _ => (CQ).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (CQ).toGroupoidStr.tgt_unit _
    mor_comp := fun x y e => by
      have e' : x.2 = y.2 := e
      change (CQ).toGroupoidStr.unit (saQObjC h1 (saQSRBwd hh θx θy y.2).down) =
        (CQ).toGroupoidStr.comp ((CQ).toGroupoidStr.unit (saQObjC h1 (saQSRBwd hh θx θy x.2).down))
          ((CQ).toGroupoidStr.unit (saQObjC h1 (saQSRBwd hh θx θy y.2).down))
      rw [e']
      exact ((CQ).toGroupoidStr.unit_comp_of_eq ((CQ).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

lemma saQSRObj_injective {x x' : ULift.{1} ORQ}
    (e : saQObjC (om := om) h1 (saQSRBwd hh θx θy x).down =
      saQObjC h1 (saQSRBwd hh θx θy x').down) : x = x' :=
  saQSRBwd_injective (hh := hh) (θx := θx) (θy := θy) (ULift.ext _ _ (saQObjC_injective h1 e))

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer of the scaled and rotated disks** on `O''_q` (Definition 3.9 for the
disk structure `D.shrinkRot h θ_x θ_y`, target `Q`): `G = {1}`,
`Ψ''(a'', v) = ⊕_{κ⁻¹(a'')} exp_u(η_v)`; fully
faithful and injective on objects. -/
def saQSRUnif : (CQ).Uniformizer where
  O := ULift.{1} ORQ
  P := saQSRPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (saQSRPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy).isScSmoothMap_id
  functor := saQSRFunctor hh θx θy
  injective_obj x x' e := saQSRObj_injective hh θx θy e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := saQSRObj_injective hh θx θy
      (hs.symm.trans ((saQCat_src_eq_tgt h1 φ).trans ht))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (CQ).toGroupoidStr.unit (saQObjC h1 (saQSRBwd hh θx θy x).down) = φ
    rw [saQCat_mor_eq_unit h1 φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem saQSRUnif_obj (x : ULift.{1} ORQ) :
    (saQSRUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy).obj x =
      saQObjC h1 (saQSRBwd hh θx θy x).down := rfl

end Unif

end GWMemoir
