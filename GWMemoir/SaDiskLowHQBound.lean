import GWMemoir.SaDiskGenQBound
import GWMemoir.SaDiskLowHCore

/-!
# Norm bounds for the transitions of the disks shrunk by less than 1

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(pp. 69–74) and Theorem 2.57 (p. 58), at the constant map `u ≡ q` from two spheres joined at a
node, on `H^{3,δ₀}_c` (`secScN`).

This is `GWMemoir.SaDiskGenQBound` for the transition `(a, v) ↦ (α_h(a), η'(a, v))` of
`GWMemoir.SaDiskLowSec` and its inverse `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` of
`GWMemoir.SaDiskLowHInv`, for every `h_x, h_y > 0`.  The general lemmas (`sdg_bound_of_hom`,
`ScSplicing.core_smul`, `sdg_small_of_cont`) are those of `GWMemoir.SaDiskGenQBound`.

* **`sdlw_tr_smul`**: `η'(a, t v) = t η'(a, v)`, from the uniqueness of `η'` (`sdl_tr_unique`).
* **`sdlw_tr2_smul`**: `ζ(a'', t v') = t ζ(a'', v')` on the core `O''` of the disks `D''`.
* **`sdlw_tr_norm_le`**: `‖η'(a, v)‖ ≤ C_F ‖v‖` for `|a| < ρ_F` (`sdlwρF`, `sdlwCF`).
* **`sdlw_tr2_norm_le`**: `‖ζ(a'', v')‖ ≤ C_B ‖v'‖` for `(a'', v') ∈ O''` and `|a''| < ρ_B`
  (`sdlwρB`, `sdlwCB`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Polyfold.GroupoidalCategory Neck Trans257

/-! ## 2. Homogeneity of the transition and of its inverse -/

section Hom

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PK" => saPairOp J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SH" => sdlSH δ h0 hmono hx0 hy0
local notation "TR" => sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
local notation "TR2" => sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
local notation "OG" =>
  ScSplicing.core (sdlwSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)
include hx0 hy0 in
/-- **`η'(a, t v) = t η'(a, v)`** for `|a| < ρ`: by the uniqueness of `η'` (Lemma 3.17 (4)),
since `t η'(a, v)` lies in the core of the new disks, has the glued part of `t v`, and agrees
with `t v` on the disc blocks and off the new disks. -/
theorem sdlw_tr_smul {a : ℂ} (hρ : ‖a‖ < sdgRho hG hx hy) (v : SE 0) (t : ℝ) :
    (TR (a, t • v)).2 = t • (TR (a, v)).2 := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [sdl_tr_zero, sdl_tr_zero]
  have hm' := sdl_mem_κ hG hx0 hy0 ha0 hρ
  have hK := sdl_tr_core J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ v
  have hgl := sdl_tr_glue J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ v
  obtain ⟨hd, hn⟩ := sdl_tr_near J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)
  refine (sdl_tr_unique J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ (t • v)
    (t • (TR (a, v)).2) ?_ ?_ ?_ ?_).symm
  · intro k
    have h1 := hK k
    change piSc δ h0 hmono hβ (sdgκ hx hy a,
      SH 0 (saPair δ h0 hmono k (TR (a, v)).2.1)) = SH 0 (saPair δ h0 hmono k (TR (a, v)).2.1)
      at h1
    change piSc δ h0 hmono hβ (sdgκ hx hy a,
      SH 0 (saPair δ h0 hmono k (t • (TR (a, v)).2.1))) =
        SH 0 (saPair δ h0 hmono k (t • (TR (a, v)).2.1))
    rw [piSc_of_mem hβ hm'] at h1 ⊢
    rw [map_smul, map_smul, map_smul, h1]
  · intro k
    simp only [map_smul]
    refine (Prod.smul_fst _ _).trans ?_
    rw [hgl k]
    exact (map_smul _ t _).symm
  · change t • (TR (a, v)).2.1.1 = t • v.1.1
    rw [hd]
  · intro k
    have e : ∀ jk, ((t • (TR (a, v)).2 : SE 0).1 - (t • v : SE 0).1).2 jk =
        t • (((TR (a, v)).2.1 - v.1).2 jk) := fun jk => by
      change (t • (TR (a, v)).2.1 - t • v.1).2 jk = _
      rw [← smul_sub]
      rfl
    rw [e, e, sdgSec_smul, sdgSec_smul, map_smul, map_smul]
    exact ⟨fun_smul_van (hn k).1 t, fun_smul_van (hn k).2 t⟩

/-- On the core `O''`, the transition undoes the inverse: `η'(ζ(a'', v')) = (a'', v')`. -/
lemma sdlw_tr_tr2_core {p : ((ScBanach.const ℂ).prod SE) 0} (hp : p ∈ OG) : TR (TR2 p) = p := by
  have e := congrArg (fun y => y.down.1)
    (sdlwFwd_sdlwBwd (ULift.up ⟨p, hp⟩ : ULift.{1} OG))
  simp only at e
  rw [sdlwFwd_of_mem (sdlwBwd_mem _)] at e
  exact e

/-- On the core `O` over the domain of the transition, the inverse undoes the transition. -/
lemma sdlw_tr2_tr_core {p : ((ScBanach.const ℂ).prod SE) 0}
    (hp : p ∈ (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core)
    (ha : ‖p.1‖ < sdgεF hG hx hy) (hκ : ‖sdgκ hx hy p.1‖ < sdgRho hG hx hy) :
    TR2 (TR p) = p := by
  have hxD : (ULift.up ⟨p, hp⟩ : ULift.{1} (saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) ∈
      sdlFwdDom J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0 := ⟨ha, hκ⟩
  have e := congrArg (fun y => y.down.1) (sdlwBwd_sdlwFwd hxD)
  simp only at e
  change TR2 (sdlwFwd J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ _).down.1 = p at e
  rw [sdlwFwd_of_mem hxD] at e
  exact e

include hx0 hy0 in
/-- **`ζ(a'', t v') = t ζ(a'', v')`** on the core `O''` of the disks `D''`. -/
theorem sdlw_tr2_smul {p : ((ScBanach.const ℂ).prod SE) 0} (hp : p ∈ OG) (t : ℝ) :
    (TR2 (p.1, t • p.2)).2 = t • (TR2 p).2 := by
  obtain ⟨hz, hz1, hz2⟩ := sdlwTr2_mem hp
  have hz' := ScSplicing.core_smul _ hz t
  have e := sdlw_tr_tr2_core J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hp
  have hT : TR ((TR2 p).1, t • (TR2 p).2) = (p.1, t • p.2) := by
    refine Prod.ext (congrArg (fun w => w.1) e) ?_
    change (TR ((TR2 p).1, t • (TR2 p).2)).2 = t • p.2
    rw [sdlw_tr_smul J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
      (hz1.trans_le (sdgεF_le_rho hG))]
    exact congrArg (fun w => t • w.2) e
  have h2 := sdlw_tr2_tr_core J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hz' hz1 hz2
  rw [hT] at h2
  rw [h2]

end Hom

/-! ## 3. The bounds -/

section Bound

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "TR" => sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
local notation "TR2" => sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
local notation "OG" =>
  ScSplicing.core (sdlwSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)

include hx0 hy0 in
lemma sdlw_tr_small : ∃ ε > 0, ∀ (a : ℂ) (v : SE 0), ‖a‖ < ε → ‖v‖ < ε → ‖(TR (a, v)).2‖ < 1 :=
  sdg_small_of_cont J hsm G δ h0 hmono hA hδ hδ0 hG (sdlRho_pos hG hx0 hy0)
    (sdl_isScSmooth_tr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ 0).continuousOn_base
    (sdl_tr_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ 0)

include hx0 hy0 in
lemma sdlw_tr2_small :
    ∃ ε > 0, ∀ (a : ℂ) (v : SE 0), ‖a‖ < ε → ‖v‖ < ε → ‖(TR2 (a, v)).2‖ < 1 :=
  sdg_small_of_cont J hsm G δ h0 hmono hA hδ hδ0 hG (sdlRho_pos hG hy0 hx0)
    (sdlw_isScSmooth_tr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ 0).continuousOn_base
    (sdlw_tr2_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ 0)

/-- The radius on which `‖η'(a, v)‖ < 1` for `|a|, ‖v‖` below it. -/
def sdlwδF : ℝ := Classical.choose (sdlw_tr_small J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)

/-- The radius on which `‖ζ(a'', v')‖ < 1` for `|a''|, ‖v'‖` below it. -/
def sdlwδB : ℝ := Classical.choose (sdlw_tr2_small J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)

/-- **The parameter disc of the forward bound**: `ρ_F = min(δ_F, ρ)`. -/
def sdlwρF : ℝ := min (sdlwδF J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) (sdgRho hG hx hy)

/-- **The parameter disc of the backward bound**: `ρ_B = min(δ_B, ρ)`. -/
def sdlwρB : ℝ := min (sdlwδB J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) (sdgRho hG hy hx)

/-- **The constant of the forward bound**, `C_F = 2 / ρ_F`. -/
def sdlwCF : ℝ := 2 / sdlwρF J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ

/-- **The constant of the backward bound**, `C_B = 2 / ρ_B`. -/
def sdlwCB : ℝ := 2 / sdlwρB J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ

lemma sdlwρF_pos : 0 < sdlwρF J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ :=
  lt_min (Classical.choose_spec (sdlw_tr_small J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)).1
    (sdlRho_pos hG hx0 hy0)

lemma sdlwρB_pos : 0 < sdlwρB J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ :=
  lt_min (Classical.choose_spec (sdlw_tr2_small J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)).1
    (sdlRho_pos hG hy0 hx0)

lemma sdlwρF_le : sdlwρF J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ≤ sdgRho hG hx hy :=
  min_le_right _ _

lemma sdlwρB_le : sdlwρB J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ≤ sdgRho hG hy hx :=
  min_le_right _ _

lemma sdlwCF_nonneg : 0 ≤ sdlwCF J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ :=
  div_nonneg zero_le_two (sdlwρF_pos J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ).le

lemma sdlwCB_nonneg : 0 ≤ sdlwCB J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ :=
  div_nonneg zero_le_two (sdlwρB_pos J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ).le

/-- **The forward bound** `‖η'(a, v)‖ ≤ C_F ‖v‖` for `|a| < ρ_F` and every `v`. -/
theorem sdlw_tr_norm_le {a : ℂ} (ha : ‖a‖ < sdlwρF J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)
    (v : SE 0) : ‖(TR (a, v)).2‖ ≤ sdlwCF J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ * ‖v‖ := by
  have hs := (Classical.choose_spec (sdlw_tr_small J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)).2
  refine sdg_bound_of_hom (fun a _ => ‖a‖ < sdgRho hG hx hy) (fun a v => (TR (a, v)).2)
    (fun _ _ _ h => h)
    (fun a v t h => sdlw_tr_smul J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ h v t)
    (sdlwρF_pos J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) (fun a v _ ha hv => ?_) a v
    (ha.trans_le (sdlwρF_le J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)) ha
  exact hs a v (ha.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))

/-- **The backward bound** `‖ζ(a'', v')‖ ≤ C_B ‖v'‖` for `(a'', v')` in the core `O''` of the
disks `D''` with `|a''| < ρ_B`. -/
theorem sdlw_tr2_norm_le {p : ((ScBanach.const ℂ).prod SE) 0} (hp : p ∈ OG)
    (hb : ‖p.1‖ < sdlwρB J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) :
    ‖(TR2 p).2‖ ≤ sdlwCB J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ * ‖p.2‖ := by
  have hs := (Classical.choose_spec (sdlw_tr2_small J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)).2
  obtain ⟨b, v⟩ := p
  refine sdg_bound_of_hom (fun b v => ((b, v) : ((ScBanach.const ℂ).prod SE) 0) ∈ OG)
    (fun b v => (TR2 (b, v)).2) (fun b v t h => ScSplicing.core_smul _ h t)
    (fun b v t h => sdlw_tr2_smul J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ h t)
    (sdlwρB_pos J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) (fun b v _ hb hv => ?_) b v hp hb
  exact hs b v (hb.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))

end Bound

end GWMemoir
