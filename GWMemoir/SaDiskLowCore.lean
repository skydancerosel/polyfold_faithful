import GWMemoir.SaCoreGen
import GWMemoir.SaDiskLowInv

/-!
# The family of the disks shrunk by less than 1 at a nodal point, on its full set `O''`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(pp. 69–74), Theorem 2.49 (p. 50) and Theorem 2.57 (p. 58), at the constant map `u ≡ q` from
two spheres joined at a node, on `H^{3,δ₀}_c` (`secScN`).

The disk structure `D''` shrinks the disks of `D` by `h_x > 0` at `x` and by `h_y > 0` at `y`,
with `H = h_x + h_y ≥ 1`, and reads its node pairs from the section (`GWMemoir.sdlSH`).  The
gluing parameter changes to `a'' = α_h(a)`, `h = (h_x + h_y)/2`, and the section changes to
`η'(a, v)` (Theorem 2.57, `GWMemoir.SaDiskLowSec`); the inverse is `ζ(a'', v')`
(`GWMemoir.SaDiskLowInv`).  Here this is assembled into a second good uniformizing family, as
in `GWMemoir.SaCoreGen`.

* **`sdlSplicing`**: the splicing of `D''`, `π''_{a''} v = v + ∑_k L_k (U(π_{a''}(sdlSH (P_k v)) -
  sdlSH (P_k v)))` over `{|a''| < sdgε2}`, an sc-smooth splicing of `H^{3,δ₀}_c`;
  **`sdl_core_iff`**: for `a'' ≠ 0` its core is the core `SaKLow` of `GWMemoir.SaDiskLowSec`.
* `sdlFwd`, `sdlBwd`: `(a, v) ↦ (α_h(a), η'(a, v))` from `{q ∈ O : |a| < sdgεF, |α_h(a)| < ρ}`
  onto the core `O''`, and `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` back;
  **`sdlFwd_isScDiffeoOn`**: an sc-diffeomorphism.
* **`sdlUnif`**: the uniformizer `{1} ⋉ O'' → saUCat`, `(a'', v') ↦ ⊕_{A_h(a'')} exp_u(η_ζ)`.
* `sdlFwd_ne`: for `a ≠ 0` the change of parameters moves `a`.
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
  {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) (hH1 : 1 ≤ hx + hy) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PK" => saPairOp J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "Ep" => Neck.scPair δ h0 hmono
local notation "LG" => sdlInsOp J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0
local notation "SH" => sdlSH δ h0 hmono hx0 hy0
local notation "UN" => sdgUn δ h0 hmono (hx := hx) (hy := hy)

include hx0 hy0 in
lemma sdl_len_b {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < sdgRho hG hx hy) :
    sdgSig hG hx hy + 2 ≤ glLength b / 2 := by
  have := lt_glLength hb0 (lt_of_lt_of_le hb (min_le_right _ _))
  linarith

/-- **The projections of `D''`**: `π''_{a''} v = v + ∑_k L_k (U(π_{a''}(sdgSh (P_k v)) -
sdgSh (P_k v)))`, with `π_{a''} = spl249_proj a''` on `E`. -/
def sdlProj (b : ℂ) : SE 0 →L[ℝ] SE 0 :=
  ContinuousLinearMap.id ℝ _ + ∑ k, (LG k 0).comp ((UN 0).comp
    ((Neck.spl249_proj δ h0 hmono hβ b - ContinuousLinearMap.id ℝ _).comp ((SH 0).comp (PK k 0))))

lemma sdlProj_apply (b : ℂ) (v : SE 0) :
    sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ b v =
      v + ∑ k, LG k 0 (UN 0 (Neck.spl249_proj δ h0 hmono hβ b (SH 0 (PK k 0 v)) -
        SH 0 (PK k 0 v))) := by
  simp only [sdlProj, add_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, sub_apply]

/-- `π''_{a''} v = v` when `π_{a''}` fixes every node pair of `v` read in the new coordinates. -/
lemma sdlProj_of (b : ℂ) (v : SE 0)
    (hv : ∀ k, Neck.spl249_proj δ h0 hmono hβ b (SH 0 (PK k 0 v)) = SH 0 (PK k 0 v)) :
    sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ b v = v := by
  rw [sdlProj_apply]
  simp only [hv, sub_self, map_zero, Finset.sum_const_zero, add_zero]

/-- `π''_0 = id`. -/
theorem sdlProj_zero (v : SE 0) : sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ 0 v = v :=
  sdlProj_of J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ 0 v fun k => by simp [Neck.spl249_proj]

section Pair

variable {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < sdgRho hG hx hy)

include hb0 hb in
/-- **The node pairs of `π''_{a''} v` in the new coordinates** are `π_{a''}` of those of `v`. -/
theorem sdlProj_pair (v : SE 0) (k : Fin (Module.finrank ℝ E)) :
    SH 0 (PK k 0 (sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ b v)) =
      piSc δ h0 hmono hβ (b, SH 0 (PK k 0 v)) := by
  have hm := sdg_b_mem hG hb hb0
  set x := SH 0 (PK k 0 v) with hxd
  set w : Fin (Module.finrank ℝ E) → Ep 0 := fun k1 => UN 0
    (Neck.spl249_proj δ h0 hmono hβ b (SH 0 (PK k1 0 v)) - SH 0 (PK k1 0 v)) with hw
  have e1 : PK k 0 (sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ b v) =
      PK k 0 v + sdgNI δ h0 hmono (sdlSig_nonneg hG hx0 hy0) (w k) := by
    rw [sdlProj_apply, map_add, map_sum]
    simp only [sdl_pair_ins, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  rw [e1, map_add]
  set z := piSc δ h0 hmono hβ (b, x) - x with hzd
  obtain ⟨u, hu⟩ : ∃ u, qP δ h0 hmono 0 u = z.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨u', hu'⟩ : ∃ u, qN δ h0 hmono 0 u = z.2.2 := Submodule.mkQ_surjective _ _
  have hz : z = (z.1, qP δ h0 hmono 0 u, qN δ h0 hmono 0 u') :=
    Prod.ext rfl (Prod.ext hu.symm hu'.symm)
  have hR2 := two_le_glLength hm.1 hm.2
  have hglue : (Phi δ h0 hmono hβ hR2 (glTwist b) 0
      (z.1, qP δ h0 hmono 0 u, qN δ h0 hmono 0 u')).1 = 0 := by
    rw [← hz, hzd, piSc_of_mem hβ hm, map_sub]
    exact (Prod.fst_sub _ _).trans (by rw [glue_piLvl, sub_self])
  have hlen := sdl_len_b hG hx0 hy0 hb0 hb
  have hσx := sdlSig_x hG hy0 (hx := hx)
  have hσy := sdlSig_y hG hx0 (hy := hy)
  have hP := sdg_kerP hβ hR2 (glTwist b) hglue (S := sdgSig hG hx hy + 1 - hx) (by linarith)
  have hN := sdg_kerN hβ hR2 (glTwist b) hglue (S := sdgSig hG hx hy + 1 - hy) (by linarith)
  have hex := sdl_exact (δ := δ) (h0 := h0) (hmono := hmono) hx0 hy0 hσx hσy
    (e := z.1) u u' hP hN
  have hw' : w k = UN 0 (z.1, qP δ h0 hmono 0 u, qN δ h0 hmono 0 u') := by
    simp only [hw]; rw [Neck.spl249_proj_apply, ← hz]
  rw [hw', hex, ← hz, hzd]
  abel

end Pair

include hx0 hy0 in
/-- **`π''_{a''} ∘ π''_{a''} = π''_{a''}`** for `|a''| < ρ`. -/
theorem sdlProj_idem {b : ℂ} (hb : ‖b‖ < sdgRho hG hx hy) :
    (sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ b).comp
      (sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ b) =
      sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ b := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  by_cases hb0 : b = 0
  · subst hb0; rw [sdlProj_zero]
  refine sdlProj_of J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ b _ fun k => ?_
  have hm := sdg_b_mem hG hb hb0
  rw [Neck.spl249_proj_apply, sdlProj_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hb0 hb,
    piSc_of_mem hβ hm, piSc_of_mem hβ hm, piLvl_idem]

include hx0 hy0 in
/-- **The points of the core over `a'' ≠ 0`**: `π''_{a''} v = v` exactly when `v` lies in the
core `SaKLow` of the disks `D''`. -/
theorem sdlProj_eq_self_iff {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < sdgRho hG hx hy) (v : SE 0) :
    sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ b v = v ↔
      SaKLow A δ h0 hmono hx0 hy0 hβ b v.1 := by
  have hm := sdg_b_mem hG hb hb0
  constructor
  · intro h k
    change piSc δ h0 hmono hβ (b, SH 0 (PK k 0 v)) = SH 0 (PK k 0 v)
    rw [← h, sdlProj_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hb0 hb,
      piSc_of_mem hβ hm, piSc_of_mem hβ hm, piLvl_idem]
  · intro h
    refine sdlProj_of J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ b v fun k => ?_
    rw [Neck.spl249_proj_apply]
    exact h k

/-- **`(a'', v) ↦ π''_{a''} v` is sc-smooth** on `{|a''| < ρ} ⊂ ℂ ⊕ H^{3,δ₀}_c`. -/
theorem sdlProj_isScSmooth :
    IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 =>
      sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ p.1 p.2 := by
  have hT := Neck.memoir_theorem_2_49_two δ h0 hmono hβ hδ0
  unfold Neck.MemoirTheorem249Two at hT
  have hU : IsScDomain (linFamDom SE) (linFamU SE (sdgRho hG hx hy)) := isScDomain_linFamU
  have hV : IsScDomain ((ScBanach.const ℂ).prod (Neck.scPair δ h0 hmono))
      {p | ‖p.1‖ < 1 / 2} := isScDomain_linFamU
  have hk : ∀ k, IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 =>
      LG k 0 (UN 0 (Neck.piSc δ h0 hmono hβ (p.1, SH 0 (PK k 0 p.2)) - SH 0 (PK k 0 p.2))) :=
    fun k => by
    have hP : IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 =>
        SH 0 (PK k 0 p.2) :=
      (((SH).comp (PK k)).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
    have hfst : IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 => p.1 :=
      ((ScBanach.const ℂ).prodFstOp SE).isScSmooth hU
    have hpi := hT.comp hU hV (hfst.scPair hU hP) fun p hp =>
      (hp : ‖p.1‖ < _).trans_le (sdgRho_half hG)
    have hsub := hpi.sub hU hP
    have hun := ((UN).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hsub
      (mapsTo_univ _ _)
    exact ((LG k).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hun
      (mapsTo_univ _ _)
  have hid : IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 => p.2 :=
    ((ScBanach.const ℂ).prodSndOp SE).isScSmooth hU
  refine (hid.add hU (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k)).congr hU
    fun p _ => ?_
  rw [sdlProj_apply]
  simp only [Neck.spl249_proj_apply]

/-! ### The parameter discs -/

include hx0 hy0 in
lemma sdlεF_pos : 0 < sdgεF hG hx hy :=
  lt_min (saCε_pos hG (sdl_h hx0 hy0)) (lt_min (sdlRho_pos hG hx0 hy0)
    (h257_ρ_pos (sdlH_nonneg hx0 hy0)))

include hx0 hy0 in
lemma sdlε2_pos : 0 < sdgε2 hG hx hy :=
  lt_min (h257_εs_pos (sdl_h hx0 hy0) (sdlεF_pos hG hx0 hy0) (sdgεF_le_ρ hG))
    (sdlRho_pos hG hx0 hy0)

include hx0 hy0 in
lemma sdl_norm_A {b : ℂ} (hb : ‖b‖ < sdgε2 hG hx hy) :
    ‖h257_A ((hx + hy) / 2) b‖ < sdgεF hG hx hy :=
  h257_norm_A_lt (sdl_h hx0 hy0) (sdlεF_pos hG hx0 hy0) (sdgεF_le_ρ hG)
    (lt_of_lt_of_le hb (min_le_left _ _))

include hx0 hy0 in
lemma sdl_κ_A {b : ℂ} (hb : ‖b‖ < sdgε2 hG hx hy) :
    sdgκ hx hy (h257_A ((hx + hy) / 2) b) = b :=
  h257_α_A (sdl_h hx0 hy0) (sdl_ok_A hx0 hy0
    ((sdl_norm_A hG hx0 hy0 hb).trans_le (sdgεF_le_H hG)))

include hx0 hy0 hH1 in
/-- **The splicing of the disks `D''`** on `H^{3,δ₀}_c`, over `{|a''| < sdgε2}`. -/
def sdlSplicing : ScSplicing (ScBanach.const ℂ) SE univ where
  V := {b | ‖b‖ < sdgε2 hG hx hy}
  proj := sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
  relOpen := ⟨isPartialQuadrant_univ _, {b | ‖b‖ < sdgε2 hG hx hy},
    isOpen_lt continuous_norm continuous_const, (inter_univ _).symm⟩
  idem b hb := sdlProj_idem J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
    ((hb : ‖b‖ < _).trans_le (sdgε2_le_rho hG))
  isScSmooth := by
    have _hH := hH1
    have e : {b : (ScBanach.const ℂ) 0 | ‖b‖ < sdgε2 hG hx hy} ×ˢ (univ : Set (SE 0)) =
        linFamU SE (sdgε2 hG hx hy) := by
      ext p; simp [linFamU]
    rw [e]
    exact (sdlProj_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ).of_subset
      isScDomain_linFamU fun p hp => (hp : ‖p.1‖ < _).trans_le (sdgε2_le_rho hG)

/-- **The core of the splicing of `D''`** is the core `SaKLow` of `GWMemoir.SaDiskLowSec` over
`a'' ≠ 0`. -/
theorem sdl_core_iff {b : ℂ} (hb0 : b ≠ 0) (v : SE 0) :
    (b, v) ∈ (sdlSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ).core ↔
      ‖b‖ < sdgε2 hG hx hy ∧ SaKLow A δ h0 hmono hx0 hy0 hβ b v.1 := by
  change (‖b‖ < sdgε2 hG hx hy ∧ sdlProj J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ b v = v) ↔ _
  refine and_congr_right fun hb => ?_
  exact sdlProj_eq_self_iff J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hb0
    (hb.trans_le (sdgε2_le_rho hG)) v

/-- Over `a'' = 0` the core of `D''` is all of `H^{3,δ₀}_c`. -/
theorem sdl_core_zero (v : SE 0) :
    ((0 : ℂ), v) ∈ (sdlSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ).core :=
  ⟨show ‖(0 : ℂ)‖ < sdgε2 hG hx hy by simpa using sdlε2_pos hG hx0 hy0,
    sdlProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ v⟩

end Splice

/-! ## 2. The change of parameters -/

section Trans

variable {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {hx hy : ℝ} {hx0 : 0 < hx} {hy0 : 0 < hy} {hH1 : 1 ≤ hx + hy} {β : ℝ → ℝ} {hβ : IsCutoff β}

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "OG" =>
  ScSplicing.core (sdlSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ)
local notation "TR" => sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
local notation "TR2" => sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- The domain of the change of parameters: `|a| < sdgεF` and `|α_h(a)| < ρ`. -/
def sdlFwdDom (_hx0 : 0 < hx) (_hy0 : 0 < hy) : Set (ULift.{1} OO) :=
  {x | ‖x.down.1.1‖ < sdgεF hG hx hy ∧ ‖sdgκ hx hy x.down.1.1‖ < sdgRho hG hx hy}

local notation "FD" => sdlFwdDom J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0

lemma isOpen_sdlFwdDom : IsOpen FD := by
  have hc : Continuous fun x : ULift.{1} OO => x.down.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)
  have hs : IsOpen {x : ULift.{1} OO | ‖x.down.1.1‖ < sdgεF hG hx hy} :=
    isOpen_lt (continuous_norm.comp hc) continuous_const
  have hκ : ContinuousOn (fun x : ULift.{1} OO => ‖sdgκ hx hy x.down.1.1‖)
      {x : ULift.{1} OO | ‖x.down.1.1‖ < sdgεF hG hx hy} := by
    refine continuous_norm.comp_continuousOn ?_
    refine ((h257_contDiffOn_α (sdl_h hx0 hy0)).continuousOn.comp hc.continuousOn) ?_
    intro x hxD
    exact (hxD : ‖x.down.1.1‖ < _).trans_le (sdgεF_le_ρ hG)
  exact hκ.isOpen_inter_preimage hs isOpen_Iio

lemma sdlTr_mem {p : ((ScBanach.const ℂ).prod SE) 0}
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

lemma sdlTr2_mem {p : ((ScBanach.const ℂ).prod SE) 0} (hp : p ∈ OG) :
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
    rw [sdl_tr2_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ]
    exact saProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG hβ v
  · have hA0 : h257_A ((hx + hy) / 2) b ≠ 0 := h257_A_ne (sdl_h hx0 hy0) hb0
    exact (saProj_eq_self_iff_saK J hsm G δ h0 hmono hA hδ hδ0 hG hβ hA0
      (hn.trans_le (sdgεF_le_a1 hG)) _).2
      (sdl_tr2_core J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ hb0
        (by rw [sdgRho_comm]; exact hb.trans_le (sdgε2_le_rho hG))
        (hn.trans_le (sdgεF_le_H hG)) v)

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ) in
/-- The point `(0, 0)` of the core of `D''`. -/
def sdlCore0 : OG := ⟨0, sdl_core_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ 0⟩

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ) in
/-- **The core of `D''` as an M-polyfold** (one chart, on `ULift`). -/
abbrev sdlPoly : MPolyfold (ULift.{1} OG) :=
  saUPolyR (sdlSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ).isScRetract_core
    (sdlCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ)

open scoped Classical in
variable (J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ) in
/-- **The change of parameters** `(a, v) ↦ (α_h(a), η'(a, v))` from `sdlFwdDom` to `O''` (with
the value `(0, 0)` elsewhere). -/
def sdlFwd (x : ULift.{1} OO) : ULift.{1} OG :=
  if hc : ‖x.down.1.1‖ < sdgεF hG hx hy ∧ ‖sdgκ hx hy x.down.1.1‖ < sdgRho hG hx hy then
    ULift.up ⟨TR x.down.1, sdlTr_mem x.down.2 hc.1 hc.2⟩
  else ULift.up (sdlCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ)

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ) in
/-- **The inverse change of parameters** `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` from `O''` to
`O`. -/
def sdlBwd (y : ULift.{1} OG) : ULift.{1} OO :=
  ULift.up ⟨TR2 y.down.1, (sdlTr2_mem y.down.2).1⟩

local notation "FW" => sdlFwd J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ
local notation "BW" => sdlBwd J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ

lemma sdlFwd_of_mem {x : ULift.{1} OO} (hxD : x ∈ FD) : (FW x).down.1 = TR x.down.1 := by
  simp only [sdlFwd]
  rw [dif_pos (show ‖x.down.1.1‖ < sdgεF hG hx hy ∧
    ‖sdgκ hx hy x.down.1.1‖ < sdgRho hG hx hy from hxD)]

lemma sdlBwd_mem (y : ULift.{1} OG) : BW y ∈ FD :=
  ⟨(sdlTr2_mem y.down.2).2.1, (sdlTr2_mem y.down.2).2.2⟩

lemma sdlBwd_sdlFwd {x : ULift.{1} OO} (hxD : x ∈ FD) : BW (FW x) = x := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  change TR2 (FW x).down.1 = x.down.1
  rw [sdlFwd_of_mem hxD]
  have hK := x.down.2
  set p := x.down.1 with hpd
  by_cases ha0 : p.1 = 0
  · have e : p = (0, p.2) := Prod.ext ha0 rfl
    rw [e, sdl_tr_zero, sdl_tr2_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ]
  · exact sdl_tr2_tr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ ha0
      (hxD.1.trans_le (sdgεF_le_rho hG)) (by rw [sdgRho_comm]; exact hxD.2)
      (hxD.1.trans_le (sdgεF_le_H hG)) p.2
      ((saProj_eq_self_iff_saK J hsm G δ h0 hmono hA hδ hδ0 hG hβ ha0 hK.1 p.2).1 hK.2)

lemma sdlFwd_sdlBwd (y : ULift.{1} OG) : FW (BW y) = y := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [sdlFwd_of_mem (sdlBwd_mem y)]
  change TR (TR2 y.down.1) = y.down.1
  have hK := y.down.2
  set p := y.down.1 with hpd
  by_cases hb0 : p.1 = 0
  · have e : p = (0, p.2) := Prod.ext hb0 rfl
    rw [e, sdl_tr2_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ, sdl_tr_zero]
  · have hc := (sdl_core_iff J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ hb0 p.2).1 hK
    have hn := sdl_norm_A hG hx0 hy0 hc.1
    exact sdl_tr_tr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ hb0
      (by rw [sdgRho_comm]; exact hc.1.trans_le (sdgε2_le_rho hG))
      (hn.trans_le (sdgεF_le_rho hG)) (hn.trans_le (sdgεF_le_H hG)) p.2 hc.2

lemma sdlBwd_injective : Injective BW := fun y y' e => by
  rw [← sdlFwd_sdlBwd y, ← sdlFwd_sdlBwd y', e]

theorem sdlFwd_image : FW '' FD = (univ : Set (ULift.{1} OG)) :=
  eq_univ_of_forall fun y => ⟨BW y, sdlBwd_mem y, sdlFwd_sdlBwd y⟩

theorem sdlBwd_image : BW '' univ = FD := by
  refine Subset.antisymm ?_ fun x hxD => ⟨FW x, mem_univ _, sdlBwd_sdlFwd hxD⟩
  rintro _ ⟨y, -, rfl⟩
  exact sdlBwd_mem y

/-- **The change of parameters is an sc-diffeomorphism** from `sdlFwdDom ⊂ O` onto the core
`O''` of the disks `D''`, with inverse `(a'', v') ↦ (A_h(a''), ζ(a'', v'))`: Theorem 2.57 for
the change of disks and for the change back. -/
theorem sdlFwd_isScDiffeoOn :
    (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (sdlPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ) FW BW FD univ := by
  refine ⟨?_, ?_, mapsTo_univ _ _, fun y _ => sdlBwd_mem y, fun x hxD => sdlBwd_sdlFwd hxD,
    fun y _ => sdlFwd_sdlBwd y⟩
  · refine saC_isScSmoothOn_retract _ _ _ _ isOpen_sdlFwdDom isScDomain_linFamU
      (sdl_isScSmooth_tr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) (fun x hxD => ?_)
      fun x hxD => sdlFwd_of_mem hxD
    exact (hxD.1.trans_le (sdgεF_le_rho hG) : _)
  · refine saC_isScSmoothOn_retract _ _ _ _ isOpen_univ isScDomain_linFamU
      (sdl_isScSmooth_tr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) (fun y _ => ?_)
      fun _ _ => rfl
    change ‖y.down.1.1‖ < sdgRho hG hy hx
    rw [sdgRho_comm]
    exact y.down.2.1.trans_le (sdgε2_le_rho hG)

/-- **The transition moves the parameter**: for `a ≠ 0`, `α_h(a) ≠ a`. -/
theorem sdlFwd_ne {x : ULift.{1} OO} (hxD : x ∈ FD) (ha : x.down.1.1 ≠ 0) :
    (FW x).down.1.1 ≠ x.down.1.1 := by
  rw [sdlFwd_of_mem hxD]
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
  (hy0 : 0 < hy) (hH1 : 1 ≤ hx + hy)

local notation "OG" =>
  ScSplicing.core (sdlSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ)
local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "BW" => sdlBwd J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ

/-- The functor `{1} ⋉ O'' → C`, `(a'', v') ↦ ⊕_{A_h(a'')} exp_u(η_ζ)`. -/
def sdlFunctor : @GroupoidFunctor _ _ _ _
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

lemma sdlObj_injective {x x' : ULift.{1} OG}
    (e : saUObjC (om := om) h1 (BW x).down = saUObjC h1 (BW x').down) : x = x' :=
  sdlBwd_injective (ULift.ext _ _ (saUObjC_injective h1 e))

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer of the disks with unequal scalings** on the full set `O''` (Definition 3.9
for the disk structure `D''`): `G = {1}`, `Ψ''(a'', v') = ⊕_{A_h(a'')} exp_u(η_{ζ(a'', v')})`;
fully faithful and injective on objects. -/
def sdlUnif : (CC).Uniformizer where
  O := ULift.{1} OG
  P := sdlPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (sdlPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ).isScSmoothMap_id
  functor := sdlFunctor hx0 hy0 hH1
  injective_obj x x' e := sdlObj_injective hx0 hy0 hH1 e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := sdlObj_injective hx0 hy0 hH1
      (hs.symm.trans ((saUCat_src_eq_tgt h1 φ).trans ht))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (CC).toGroupoidStr.unit (saUObjC h1 (BW x).down) = φ
    rw [saUCat_mor_eq_unit h1 φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem sdlUnif_obj (x : ULift.{1} OG) :
    (sdlUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1).obj x =
      saUObjC h1 (BW x).down := rfl

end Unif

end GWMemoir
