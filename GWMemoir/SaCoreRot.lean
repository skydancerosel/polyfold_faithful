import GWMemoir.SaCoreShrink
import GWMemoir.SaSecRot

/-!
# The family of the scaled and rotated disks on its full set `O''`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(pp. 70–74), with Theorem 2.49 on `H^{3,δ₀}_c` (`GWMemoir.SaSpliceCore`), at the constant map
`u ≡ q` from two spheres joined at a node.

The disk structure `D'' = D.shrinkRot h θ_x θ_y` (`GWMemoir.SaDiskRot`) changes the gluing
parameter to `a'' = κ(a) = e^{-2πiΔ} α_h(a)`, `Δ = θ_y - θ_x` (Lemma 3.14), and leaves the
section unchanged (Lemma 3.17 on all of `H^{3,δ₀}_c`, `GWMemoir.SaSecRot`).  Here this is
assembled into a second good uniformizing family, as `GWMemoir.SaCoreShrink` does for `h ≥ 0`
and `θ_x = θ_y = 0`.

* **`saSRSplicing`**: the splicing of `D''`, `π''_{a''} = π_{κ⁻¹(a'')}` over
  `{|a''| < saCε' h}` (`κ⁻¹(a'') = A_h(e^{2πiΔ} a'')`), an sc-smooth splicing of `H^{3,δ₀}_c`;
  **`saSR_core_iff`**: for `a'' ≠ 0` its core is the core `SaKSR` of `GWMemoir.SaSecRot`.
* `saSRFwd`, `saSRBwd`: `(a, v) ↦ (κ(a), v)` from `{q ∈ O : |a| < saCε h}` onto the core `O''`,
  and `(a'', v) ↦ (κ⁻¹(a''), v)` back; **`saSRFwd_isScDiffeoOn`**: an sc-diffeomorphism.
* **`saSRUnif`**: the uniformizer `{1} ⋉ O'' → saUCat`, `(a'', v) ↦ ⊕_{κ⁻¹(a'')} exp_u(η_v)`.
* `saSRFwd_ne`: for `a ≠ 0` the change of parameters moves `a` when `h > 0` or `Δ ∉ ℤ`;
  `saSRFwd_ne_shrink`: for `Δ ∉ ℤ` it is not the change of parameters of any shrinking.

## Reading

As in `GWMemoir.SaCoreShrink`, the objects of the second family are represented, in each
isomorphism class, on the glued surface `S_{κ⁻¹(a'')}` of `D`: by Lemma 3.14
(`lemSR_equiv`) and Lemma 3.17 (2), `⊕''_{a''} exp_u(η) = ⊕_a exp_u(η) ∘ φ_a⁻¹` with
`a = κ⁻¹(a'')`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck Trans257

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The splicing of the scaled and rotated disks -/

section Splice

variable (J : AlmostComplexStructure E E) {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h : ℝ} (hh : 0 ≤ h) (θx θy : ℝ)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "κ" => lemSR_κ h (θy - θx)
local notation "κi" => lemSR_inv h (θy - θx)

include hh in
lemma saSR_norm_inv {a : ℂ} (ha : ‖a‖ < saCε' hG h) : ‖κi a‖ < saCε hG h :=
  saC_norm_A hG hh (by rwa [norm_lemRot_c_mul])

include hh in
lemma saSR_norm_κ {a : ℂ} (ha : ‖a‖ < saCε hG h) : ‖κ a‖ < saCε' hG h := by
  rw [norm_lemSR_κ]; exact saC_norm_α hG hh ha

include hh in
lemma saSR_κ_inv {a : ℂ} (ha : ‖a‖ < saCε' hG h) : κ (κi a) = a := by
  rw [lemSR_κ, lemSR_inv, saC_α_A hG hh (by rwa [norm_lemRot_c_mul]), lemRot_c_mul_neg']

include hh in
lemma saSR_inv_κ {a : ℂ} (ha : ‖a‖ < saCε hG h) : κi (κ a) = a := by
  rw [lemSR_κ, lemSR_inv, lemRot_c_neg_mul, saC_A_α hG hh ha]

variable (h) in
/-- `(a'', v) ↦ (κ⁻¹(a''), v)` on `ℂ ⊕ X`. -/
def saSRBwdA (Δ : ℝ) (X : ScBanach) (p : ((ScBanach.const ℂ).prod X) 0) :
    ((ScBanach.const ℂ).prod X) 0 :=
  (lemSR_inv h Δ p.1, p.2)

include hh in
omit [FiniteDimensional ℝ E] in
/-- `(a'', v) ↦ (κ⁻¹(a''), v)` is sc-smooth on `ℂ ⊕ X`. -/
theorem saSRBwdA_isScSmooth (Δ : ℝ) (X : ScBanach) :
    IsScSmooth (univ : Set (((ScBanach.const ℂ).prod X) 0)) (saSRBwdA h Δ X) := by
  have hU := isScDomain_univ ((ScBanach.const ℂ).prod X)
  have hB := isScDomain_univ (ScBanach.const ℂ)
  have hg : IsScSmooth (E := ScBanach.const ℂ) (F := ScBanach.const ℂ) univ
      (fun a : (ScBanach.const ℂ) 0 => (lemSR_inv h Δ a : (ScBanach.const ℂ) 0)) :=
    isScSmooth_of_contDiffOn_const_finiteDim hB (lemSR_contDiff_inv hh Δ).contDiffOn
  have h1 := IsScSmooth.comp (E := (ScBanach.const ℂ).prod X) (F := ScBanach.const ℂ)
    (G := ScBanach.const ℂ) (U := univ) (V := univ)
    (g := fun a : (ScBanach.const ℂ) 0 => (lemSR_inv h Δ a : (ScBanach.const ℂ) 0))
    (f := ScBanach.prodFstOp (ScBanach.const ℂ) X 0) hU hB hg
      ((ScBanach.prodFstOp (ScBanach.const ℂ) X).isScSmooth hU) (mapsTo_univ _ _)
  exact IsScSmooth.scPair hU h1 ((ScBanach.prodSndOp (ScBanach.const ℂ) X).isScSmooth hU)

variable (h) in
/-- The projections of `D''`: `π''_{a''} = π_{κ⁻¹(a'')}`. -/
def saSRProj (a : ℂ) : SE 0 →L[ℝ] SE 0 :=
  saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ (κi a)

include hh in
/-- **The splicing of the scaled and rotated disks** on `H^{3,δ₀}_c`,
`π''_{a''} = π_{κ⁻¹(a'')}` over `{|a''| < saCε' h}`. -/
def saSRSplicing : ScSplicing (ScBanach.const ℂ) SE univ where
  V := {a | ‖a‖ < saCε' hG h}
  proj := saSRProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ h θx θy
  relOpen := ⟨isPartialQuadrant_univ _, {a | ‖a‖ < saCε' hG h},
    isOpen_lt continuous_norm continuous_const, (inter_univ _).symm⟩
  idem a ha := saProj_idem J hsm G δ h0 hmono hA hδ hδ0 hG hβ
    ((saSR_norm_inv hG hh θx θy ha).trans_le (saCε_le_a1 hG))
  isScSmooth := by
    rw [saShBall_prod]
    have hU := isScDomain_famDom (X := SE) (isOpen_lt continuous_norm continuous_const :
      IsOpen {a : ℂ | ‖a‖ < saCε' hG h})
    have hV : IsScDomain (linFamDom SE) (linFamU SE (saA1 hG)) := isScDomain_linFamU
    have hb := (saSRBwdA_isScSmooth hh (θy - θx) SE).of_subset hU (subset_univ _)
    have := (saProj_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG hβ).comp hU hV hb
      fun p hp => ((saSR_norm_inv hG hh θx θy hp).trans_le (saCε_le_a1 hG) : _)
    exact this

include hh in
/-- **The core of the splicing of `D''`** is the core `SaKSR` of `GWMemoir.SaSecRot` over
`a'' ≠ 0`. -/
theorem saSR_core_iff {a : ℂ} (ha0 : a ≠ 0) (v : SE 0) :
    (a, v) ∈ (saSRSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy).core ↔
      ‖a‖ < saCε' hG h ∧ SaKSR A δ h0 hmono hβ hh θx θy a v.1 := by
  change (‖a‖ < saCε' hG h ∧ saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ (κi a) v = v) ↔ _
  refine and_congr_right fun ha => ?_
  have hA0 : κi a ≠ 0 := h257_A_ne hh (lemRot_c_mul_ne _ ha0)
  have hn := saSR_norm_inv hG hh θx θy ha
  rw [saProj_eq_self_iff_saK J hsm G δ h0 hmono hA hδ hδ0 hG hβ hA0
    (hn.trans_le (saCε_le_a1 hG)) v,
    saSR_K_iff hβ hh θx θy hA0 (hn.trans_le (saCε_le_ρ hG)) v.1, saSR_κ_inv hG hh θx θy ha]

include hh in
/-- Over `a'' = 0` the core of `D''` is all of `H^{3,δ₀}_c`. -/
theorem saSR_core_zero (v : SE 0) :
    ((0 : ℂ), v) ∈ (saSRSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy).core := by
  refine ⟨show ‖(0 : ℂ)‖ < saCε' hG h by simpa using saCε'_pos hG hh, ?_⟩
  change saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ (κi 0) v = v
  rw [lemSR_inv_zero]
  exact saProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG hβ v

end Splice

/-! ## 2. The change of parameters -/

section Trans

variable {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h : ℝ} {hh : 0 ≤ h} {θx θy : ℝ}

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "OR" =>
  ScSplicing.core (saSRSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy)
local notation "FD" => saFwdDom J hsm G δ h0 hmono hA hδ hδ0 hG hβ h

lemma saSRTr_mem {p : ((ScBanach.const ℂ).prod SE) 0}
    (hp : p ∈ (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core) (ha : ‖p.1‖ < saCε hG h) :
    saSRTr SE h (θy - θx) p ∈ OR := by
  refine ⟨saSR_norm_κ hG hh θx θy ha, ?_⟩
  change saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ
    (lemSR_inv h (θy - θx) (lemSR_κ h (θy - θx) p.1)) p.2 = p.2
  rw [saSR_inv_κ hG hh θx θy ha]
  exact hp.2

lemma saSRBwdA_mem {p : ((ScBanach.const ℂ).prod SE) 0} (hp : p ∈ OR) :
    saSRBwdA h (θy - θx) SE p ∈ (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core ∧
      ‖(saSRBwdA h (θy - θx) SE p).1‖ < saCε hG h := by
  have hn := saSR_norm_inv hG hh θx θy hp.1
  exact ⟨⟨hn.trans_le (saCε_le_a1 hG), hp.2⟩, hn⟩

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy) in
/-- The point `(0, 0)` of the core of `D''`. -/
def saSRCore0 : OR := ⟨0, saSR_core_zero J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy 0⟩

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy) in
/-- **The core of `D''` as an M-polyfold** (one chart, on `ULift`). -/
abbrev saSRPoly : MPolyfold (ULift.{1} OR) :=
  saUPolyR (saSRSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy).isScRetract_core
    (saSRCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy)

open scoped Classical in
variable (hh θx θy) in
/-- **The change of parameters** `(a, v) ↦ (κ(a), v)` from `{|a| < saCε h}` to `O''` (with
the value `(0, 0)` elsewhere). -/
def saSRFwd (x : ULift.{1} OO) : ULift.{1} OR :=
  if hx : ‖x.down.1.1‖ < saCε hG h then
    ULift.up ⟨saSRTr SE h (θy - θx) x.down.1, saSRTr_mem x.down.2 hx⟩
  else ULift.up (saSRCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy)

variable (hh θx θy) in
/-- **The inverse change of parameters** `(a'', v) ↦ (κ⁻¹(a''), v)` from `O''` to `O`. -/
def saSRBwd (y : ULift.{1} OR) : ULift.{1} OO :=
  ULift.up ⟨saSRBwdA h (θy - θx) SE y.down.1, (saSRBwdA_mem y.down.2).1⟩

lemma saSRFwd_of_mem {x : ULift.{1} OO} (hx : ‖x.down.1.1‖ < saCε hG h) :
    (saSRFwd hh θx θy x).down.1 = saSRTr SE h (θy - θx) x.down.1 := by
  simp only [saSRFwd, dif_pos hx]

lemma saSRBwd_mem (y : ULift.{1} OR) : saSRBwd hh θx θy y ∈ FD := (saSRBwdA_mem y.down.2).2

lemma saSRBwd_saSRFwd {x : ULift.{1} OO} (hx : x ∈ FD) :
    saSRBwd hh θx θy (saSRFwd hh θx θy x) = x := by
  refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ ?_))
  · change lemSR_inv h (θy - θx) (saSRFwd hh θx θy x).down.1.1 = x.down.1.1
    rw [saSRFwd_of_mem hx]
    exact saSR_inv_κ hG hh θx θy hx
  · change (saSRFwd hh θx θy x).down.1.2 = x.down.1.2
    rw [saSRFwd_of_mem hx]
    rfl

lemma saSRFwd_saSRBwd (y : ULift.{1} OR) : saSRFwd hh θx θy (saSRBwd hh θx θy y) = y := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [saSRFwd_of_mem (saSRBwd_mem y)]
  exact Prod.ext (saSR_κ_inv hG hh θx θy y.down.2.1) rfl

lemma saSRBwd_injective : Injective (saSRBwd (J := J) (hsm := hsm) (G := G) (h0 := h0)
    (hmono := hmono) (hA := hA) (hδ := hδ) (hδ0 := hδ0) (hG := hG) (hβ := hβ) hh θx θy) :=
  fun y y' e => by
  rw [← saSRFwd_saSRBwd y, ← saSRFwd_saSRBwd y', e]

theorem saSRFwd_image : saSRFwd hh θx θy '' FD = (univ : Set (ULift.{1} OR)) :=
  eq_univ_of_forall fun y => ⟨saSRBwd hh θx θy y, saSRBwd_mem y, saSRFwd_saSRBwd y⟩

theorem saSRBwd_image : saSRBwd hh θx θy '' univ = FD := by
  refine Subset.antisymm ?_ fun x hx => ⟨saSRFwd hh θx θy x, mem_univ _, saSRBwd_saSRFwd hx⟩
  rintro _ ⟨y, -, rfl⟩
  exact saSRBwd_mem y

/-- **The change of parameters is an sc-diffeomorphism** from `{q ∈ O : |a| < saCε h}` onto
the core `O''` of the scaled and rotated disks, with inverse `(a'', v) ↦ (κ⁻¹(a''), v)`
(Lemmas 3.16 and 3.17 (4) on all of `H^{3,δ₀}_c`). -/
theorem saSRFwd_isScDiffeoOn :
    (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (saSRPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy) (saSRFwd hh θx θy)
        (saSRBwd hh θx θy) (FD) univ := by
  refine ⟨?_, ?_, mapsTo_univ _ _, fun y _ => saSRBwd_mem y, fun x hx => saSRBwd_saSRFwd hx,
    fun y _ => saSRFwd_saSRBwd y⟩
  · refine saC_isScSmoothOn_retract _ _ _ _ isOpen_saFwdDom
      (isScDomain_famDom (X := SE) (h257_isOpen_ball (h := h)))
      (saSR_isScSmooth_transition (J := J) (hsm := hsm) (G := G) (hA := hA) (hδ := hδ)
        (hδ0 := hδ0) (hG := hG) (hh := hh) _) (fun x hx => ?_) fun x hx => saSRFwd_of_mem hx
    exact (hx : ‖x.down.1.1‖ < _).trans_le (saCε_le_ρ hG)
  · exact saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
      (saSRBwdA_isScSmooth hh (θy - θx) SE) (fun _ _ => mem_univ _) fun _ _ => rfl

/-- **The transition moves the parameter**: for `a ≠ 0`, `κ(a) ≠ a` when `h > 0` or
`θ_y - θ_x ∉ ℤ`. -/
theorem saSRFwd_ne (hne : 0 < h ∨ ∀ k : ℤ, θy - θx ≠ k) {x : ULift.{1} OO} (hx : x ∈ FD)
    (ha : x.down.1.1 ≠ 0) : (saSRFwd hh θx θy x).down.1.1 ≠ x.down.1.1 := by
  rw [saSRFwd_of_mem hx]
  exact lemSR_κ_ne_self hh ha ((hx : ‖x.down.1.1‖ < _).trans_le (saCε_le_ρ hG)) _ hne

/-- **The transition is not a shrinking**: for `θ_y - θ_x ∉ ℤ` and `a ≠ 0`, `κ(a) ≠ α_{h'}(a)`
for every `h' ≥ 0` with `|a| < ρ_{h'}`. -/
theorem saSRFwd_ne_shrink (hΔ : ∀ k : ℤ, θy - θx ≠ k) {x : ULift.{1} OO} (hx : x ∈ FD)
    (ha : x.down.1.1 ≠ 0) {h' : ℝ} (hh' : 0 ≤ h') (hρ' : ‖x.down.1.1‖ < h257_ρ h') :
    (saSRFwd hh θx θy x).down.1.1 ≠ h257_α h' x.down.1.1 := by
  rw [saSRFwd_of_mem hx]
  exact lemSR_κ_ne_shrink hh ha ((hx : ‖x.down.1.1‖ < _).trans_le (saCε_le_ρ hG)) _ hΔ hh' hρ'

end Trans

/-! ## 3. The uniformizer of the scaled and rotated disks -/

section Unif

variable {om : SymplecticForm E E} {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {h : ℝ} (hh : 0 ≤ h) (θx θy : ℝ)

local notation "OR" =>
  ScSplicing.core (saSRSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy)
local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

/-- The functor `{1} ⋉ O'' → C`, `(a'', v) ↦ ⊕_{κ⁻¹(a'')} exp_u(η_v)`. -/
def saSRFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} OR) _ trivAct) (CC).toGroupoidStr :=
  letI := trivAct (Q := OR)
  { obj := fun x => saUObjC h1 (saSRBwd hh θx θy x).down
    mor := fun p => (CC).toGroupoidStr.unit (saUObjC h1 (saSRBwd hh θx θy p.2).down)
    src_mor := fun _ => (CC).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (CC).toGroupoidStr.tgt_unit _
    mor_comp := fun x y e => by
      have e' : x.2 = y.2 := e
      change (CC).toGroupoidStr.unit (saUObjC h1 (saSRBwd hh θx θy y.2).down) =
        (CC).toGroupoidStr.comp
          ((CC).toGroupoidStr.unit (saUObjC h1 (saSRBwd hh θx θy x.2).down))
          ((CC).toGroupoidStr.unit (saUObjC h1 (saSRBwd hh θx θy y.2).down))
      rw [e']
      exact ((CC).toGroupoidStr.unit_comp_of_eq ((CC).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

lemma saSRObj_injective {x x' : ULift.{1} OR}
    (e : saUObjC (om := om) h1 (saSRBwd hh θx θy x).down =
      saUObjC h1 (saSRBwd hh θx θy x').down) : x = x' :=
  saSRBwd_injective (ULift.ext _ _ (saUObjC_injective h1 e))

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer of the scaled and rotated disks** on the full set `O''` (Definition 3.9
for the disk structure `D.shrinkRot h θ_x θ_y`): `G = {1}`,
`Ψ''(a'', v) = ⊕_{κ⁻¹(a'')} exp_u(η_v)`; fully faithful and injective on objects. -/
def saSRUnif : (CC).Uniformizer where
  O := ULift.{1} OR
  P := saSRPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (saSRPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy).isScSmoothMap_id
  functor := saSRFunctor hh θx θy
  injective_obj x x' e := saSRObj_injective hh θx θy e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := saSRObj_injective hh θx θy
      (hs.symm.trans ((saUCat_src_eq_tgt h1 φ).trans ht))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (CC).toGroupoidStr.unit (saUObjC h1 (saSRBwd hh θx θy x).down) = φ
    rw [saUCat_mor_eq_unit h1 φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem saSRUnif_obj (x : ULift.{1} OR) :
    (saSRUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy).obj x =
      saUObjC h1 (saSRBwd hh θx θy x).down := rfl

end Unif

end GWMemoir
