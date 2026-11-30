import GWMemoir.SaCoreGen

/-!
# Norm bounds for the transitions of the disks with unequal scalings

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(pp. 69–74) and Theorem 2.57 (p. 58), at the constant map `u ≡ q` from two spheres joined at a
node, on `H^{3,δ₀}_c` (`secScN`).

The transition `(a, v) ↦ (α_h(a), η'(a, v))` of `GWMemoir.SaDiskGenSec` and its inverse
`(a'', v') ↦ (A_h(a''), ζ(a'', v'))` of `GWMemoir.SaDiskGenInv` change the section.  To carry
the condition `‖v‖ < r_q / (K + 1)` of `O_q` across them, the sections are bounded linearly.

* **`sdg_tr_smul`**: `η'(a, t v) = t η'(a, v)`, from the uniqueness of `η'` (Lemma 3.17 (4),
  `sdg_tr_unique`): `t η'(a, v)` has the four properties which characterize `η'(a, t v)`.
* **`sdg_tr2_smul`**: `ζ(a'', t v') = t ζ(a'', v')` on the core `O''` of the disks `D''`: the
  transition maps `(A_h(a''), t ζ)` to `(a'', t v')`, and the inverse undoes it on the core.
* `sdg_bound_of_hom`: a positively homogeneous map which is small on a ball is bounded linearly.
* **`sdg_tr_norm_le`**: `‖η'(a, v)‖ ≤ C_F ‖v‖` for `|a| < ρ_F` (`sdgρF`, `sdgCF`).
* **`sdg_tr2_norm_le`**: `‖ζ(a'', v')‖ ≤ C_B ‖v'‖` for `(a'', v') ∈ O''` and `|a''| < ρ_B`
  (`sdgρB`, `sdgCB`).

The constants come from the continuity of the two transitions at `(0, 0)` on level `0`, which
is part of their sc-smoothness (`sdg_isScSmooth_tr`, `sdg_isScSmooth_tr2`); both maps send
`(0, 0)` to `(0, 0)` (`sdg_tr_zero`, `sdg_tr2_zero`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Polyfold.GroupoidalCategory Neck Trans257

/-! ## 1. A linear bound from homogeneity -/

/-- **A homogeneous map which is small on a ball is bounded linearly**: if `f a (t v) = t f a v`
on a set of pairs closed under `v ↦ t v`, and `‖f a v‖ < 1` for `|a|, ‖v‖ < ε`, then
`‖f a v‖ ≤ (2 / ε) ‖v‖` for `|a| < ε`. -/
theorem sdg_bound_of_hom {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : ℂ → X → Prop) (f : ℂ → X → Y)
    (hP : ∀ a v (t : ℝ), P a v → P a (t • v))
    (hf : ∀ a v (t : ℝ), P a v → f a (t • v) = t • f a v) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ a v, P a v → ‖a‖ < ε → ‖v‖ < ε → ‖f a v‖ < 1) :
    ∀ a v, P a v → ‖a‖ < ε → ‖f a v‖ ≤ 2 / ε * ‖v‖ := by
  intro a v hv ha
  rcases eq_or_ne v 0 with rfl | hv0
  · have e := hf a 0 0 hv
    rw [zero_smul, zero_smul] at e
    rw [e, norm_zero, norm_zero, mul_zero]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set t : ℝ := ε / (2 * ‖v‖) with ht
  have ht0 : 0 < t := div_pos hε (by positivity)
  have htv : ‖t • v‖ = ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht0.le, ht]
    field_simp
  have h1 := hc a (t • v) (hP a v t hv) ha (by rw [htv]; exact half_lt_self hε)
  rw [hf a v t hv, norm_smul, Real.norm_of_nonneg ht0.le] at h1
  have e2 : 2 / ε * ‖v‖ = 1 / t := by rw [ht]; field_simp
  rw [e2, le_div_iff₀ ht0]
  linarith

/-- A splicing core is closed under `(v, e) ↦ (v, t e)`. -/
lemma ScSplicing.core_smul {W F : ScBanach} {C : Set (W 0)} (S : ScSplicing W F C)
    {p : (W.prod F) 0} (hp : p ∈ S.core) (t : ℝ) : ((p.1, t • p.2) : (W.prod F) 0) ∈ S.core :=
  ⟨hp.1, by
    change S.proj p.1 (t • p.2) = t • p.2
    rw [map_smul, hp.2]⟩

/-! ## 2. Homogeneity of the transition and of its inverse -/

section Hom

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {hx hy : ℝ} (hx1 : 1 ≤ hx) (hy1 : 1 ≤ hy) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PK" => saPairOp J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SH" => sdgSh δ h0 hmono (zero_le_one.trans hx1) (zero_le_one.trans hy1)
local notation "TR" => sdgTr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
local notation "TR2" => sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
local notation "OG" =>
  ScSplicing.core (sdgSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)
local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma fun_smul_van {I : Set ℝ} {f : Lp ℝ 2 cyl} (hf : Van I f) (t : ℝ) : Van I (t • f) := by
  filter_upwards [hf, Lp.coeFn_smul t f] with x h1 h2 hx
  rw [h2, Pi.smul_apply, h1 hx, smul_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma sdgSec_smul {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) (b : (Neck.scCylC δ h0 hmono) 0) :
    sdgSec δ h0 hmono hσ (t • b) = t • sdgSec δ h0 hmono hσ b := by
  simp only [sdgSec]
  change t • (show H0 from b.2) + (t • b.1) • saEP δ h0 hmono hσ 0 =
    t • ((show H0 from b.2) + b.1 • saEP δ h0 hmono hσ 0)
  rw [smul_add, smul_eq_mul, mul_smul]

include hx1 hy1 in
/-- **`η'(a, t v) = t η'(a, v)`** for `|a| < ρ`: by the uniqueness of `η'` (Lemma 3.17 (4)),
since `t η'(a, v)` lies in the core of the new disks, has the glued part of `t v`, and agrees
with `t v` on the disc blocks and off the new disks. -/
theorem sdg_tr_smul {a : ℂ} (hρ : ‖a‖ < sdgRho hG hx hy) (v : SE 0) (t : ℝ) :
    (TR (a, t • v)).2 = t • (TR (a, v)).2 := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [sdg_tr_zero, sdg_tr_zero]
  have hm' := sdg_mem_κ hG hx1 hy1 ha0 hρ
  have hK := sdg_tr_core J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ ha0 hρ v
  have hgl := sdg_tr_glue J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ ha0 hρ v
  obtain ⟨hd, hn⟩ := sdg_tr_near J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (a, v)
  refine (sdg_tr_unique J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ ha0 hρ (t • v)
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
    rw [map_smul, map_smul, map_smul, map_smul, map_smul]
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
lemma sdg_tr_tr2_core {p : ((ScBanach.const ℂ).prod SE) 0} (hp : p ∈ OG) : TR (TR2 p) = p := by
  have e := congrArg (fun y => y.down.1)
    (sdgFwd_sdgBwd (ULift.up ⟨p, hp⟩ : ULift.{1} OG))
  simp only at e
  rw [sdgFwd_of_mem (sdgBwd_mem _)] at e
  exact e

/-- On the core `O` over the domain of the transition, the inverse undoes the transition. -/
lemma sdg_tr2_tr_core {p : ((ScBanach.const ℂ).prod SE) 0}
    (hp : p ∈ (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core)
    (ha : ‖p.1‖ < sdgεF hG hx hy) (hκ : ‖sdgκ hx hy p.1‖ < sdgRho hG hx hy) :
    TR2 (TR p) = p := by
  have hxD : (ULift.up ⟨p, hp⟩ : ULift.{1} (saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) ∈
      sdgFwdDom J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1 := ⟨ha, hκ⟩
  have e := congrArg (fun y => y.down.1) (sdgBwd_sdgFwd hxD)
  simp only at e
  change TR2 (sdgFwd J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ _).down.1 = p at e
  rw [sdgFwd_of_mem hxD] at e
  exact e

include hx1 hy1 in
/-- **`ζ(a'', t v') = t ζ(a'', v')`** on the core `O''` of the disks `D''`. -/
theorem sdg_tr2_smul {p : ((ScBanach.const ℂ).prod SE) 0} (hp : p ∈ OG) (t : ℝ) :
    (TR2 (p.1, t • p.2)).2 = t • (TR2 p).2 := by
  obtain ⟨hz, hz1, hz2⟩ := sdgTr2_mem hp
  have hz' := ScSplicing.core_smul _ hz t
  have e := sdg_tr_tr2_core J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ hp
  have hT : TR ((TR2 p).1, t • (TR2 p).2) = (p.1, t • p.2) := by
    refine Prod.ext (congrArg (fun w => w.1) e) ?_
    change (TR ((TR2 p).1, t • (TR2 p).2)).2 = t • p.2
    rw [sdg_tr_smul J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
      (hz1.trans_le (sdgεF_le_rho hG))]
    exact congrArg (fun w => t • w.2) e
  have h2 := sdg_tr2_tr_core J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ hz' hz1 hz2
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
  {hx hy : ℝ} (hx1 : 1 ≤ hx) (hy1 : 1 ≤ hy) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "TR" => sdgTr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
local notation "TR2" => sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
local notation "OG" =>
  ScSplicing.core (sdgSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)

/-- A map on `ℂ ⊕ H^{3,δ₀}_c`, continuous at `0` on level `0` with value `0`, has its section
part below `1` on a ball. -/
lemma sdg_small_of_cont {F : ((ScBanach.const ℂ).prod SE) 0 → ((ScBanach.const ℂ).prod SE) 0}
    {r : ℝ} (hr : 0 < r) (hF : ContinuousOn F (linFamU SE r)) (h0F : F 0 = 0) :
    ∃ ε > 0, ∀ (a : ℂ) (v : SE 0), ‖a‖ < ε → ‖v‖ < ε → ‖(F (a, v)).2‖ < 1 := by
  have hU : IsOpen (linFamU SE r) := isOpen_lt (continuous_norm.comp continuous_fst)
    continuous_const
  have h0U : (0 : ((ScBanach.const ℂ).prod SE) 0) ∈ linFamU SE r := by
    change ‖(0 : ℂ)‖ < r
    rw [norm_zero]
    exact hr
  have hca := hF.continuousAt (hU.mem_nhds h0U)
  obtain ⟨ε, hε, hεF⟩ := Metric.continuousAt_iff.1 hca 1 one_pos
  refine ⟨ε, hε, fun a v ha hv => ?_⟩
  have h1 : dist ((a, v) : ((ScBanach.const ℂ).prod SE) 0) 0 < ε := by
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt ha hv
  have h2 := hεF h1
  rw [h0F, dist_zero_right] at h2
  exact (norm_snd_le _).trans_lt h2

include hx1 hy1 in
lemma sdg_tr_small : ∃ ε > 0, ∀ (a : ℂ) (v : SE 0), ‖a‖ < ε → ‖v‖ < ε → ‖(TR (a, v)).2‖ < 1 :=
  sdg_small_of_cont J hsm G δ h0 hmono hA hδ hδ0 hG (sdgRho_pos hG hx1 hy1)
    (sdg_isScSmooth_tr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ 0).continuousOn_base
    (sdg_tr_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ 0)

include hx1 hy1 in
lemma sdg_tr2_small :
    ∃ ε > 0, ∀ (a : ℂ) (v : SE 0), ‖a‖ < ε → ‖v‖ < ε → ‖(TR2 (a, v)).2‖ < 1 :=
  sdg_small_of_cont J hsm G δ h0 hmono hA hδ hδ0 hG (sdgRho_pos hG hy1 hx1)
    (sdg_isScSmooth_tr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ 0).continuousOn_base
    (sdg_tr2_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ 0)

/-- The radius on which `‖η'(a, v)‖ < 1` for `|a|, ‖v‖` below it. -/
def sdgδF : ℝ := Classical.choose (sdg_tr_small J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)

/-- The radius on which `‖ζ(a'', v')‖ < 1` for `|a''|, ‖v'‖` below it. -/
def sdgδB : ℝ := Classical.choose (sdg_tr2_small J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)

/-- **The parameter disc of the forward bound**: `ρ_F = min(δ_F, ρ)`. -/
def sdgρF : ℝ := min (sdgδF J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) (sdgRho hG hx hy)

/-- **The parameter disc of the backward bound**: `ρ_B = min(δ_B, ρ)`. -/
def sdgρB : ℝ := min (sdgδB J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) (sdgRho hG hy hx)

/-- **The constant of the forward bound**, `C_F = 2 / ρ_F`. -/
def sdgCF : ℝ := 2 / sdgρF J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ

/-- **The constant of the backward bound**, `C_B = 2 / ρ_B`. -/
def sdgCB : ℝ := 2 / sdgρB J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ

lemma sdgρF_pos : 0 < sdgρF J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ :=
  lt_min (Classical.choose_spec (sdg_tr_small J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)).1
    (sdgRho_pos hG hx1 hy1)

lemma sdgρB_pos : 0 < sdgρB J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ :=
  lt_min (Classical.choose_spec (sdg_tr2_small J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)).1
    (sdgRho_pos hG hy1 hx1)

lemma sdgρF_le : sdgρF J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ ≤ sdgRho hG hx hy :=
  min_le_right _ _

lemma sdgρB_le : sdgρB J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ ≤ sdgRho hG hy hx :=
  min_le_right _ _

lemma sdgCF_nonneg : 0 ≤ sdgCF J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ :=
  div_nonneg zero_le_two (sdgρF_pos J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ).le

lemma sdgCB_nonneg : 0 ≤ sdgCB J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ :=
  div_nonneg zero_le_two (sdgρB_pos J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ).le

/-- **The forward bound** `‖η'(a, v)‖ ≤ C_F ‖v‖` for `|a| < ρ_F` and every `v`. -/
theorem sdg_tr_norm_le {a : ℂ} (ha : ‖a‖ < sdgρF J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)
    (v : SE 0) : ‖(TR (a, v)).2‖ ≤ sdgCF J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ * ‖v‖ := by
  have hs := (Classical.choose_spec (sdg_tr_small J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)).2
  refine sdg_bound_of_hom (fun a _ => ‖a‖ < sdgRho hG hx hy) (fun a v => (TR (a, v)).2)
    (fun _ _ _ h => h)
    (fun a v t h => sdg_tr_smul J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ h v t)
    (sdgρF_pos J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) (fun a v _ ha hv => ?_) a v
    (ha.trans_le (sdgρF_le J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)) ha
  exact hs a v (ha.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))

/-- **The backward bound** `‖ζ(a'', v')‖ ≤ C_B ‖v'‖` for `(a'', v')` in the core `O''` of the
disks `D''` with `|a''| < ρ_B`. -/
theorem sdg_tr2_norm_le {p : ((ScBanach.const ℂ).prod SE) 0} (hp : p ∈ OG)
    (hb : ‖p.1‖ < sdgρB J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) :
    ‖(TR2 p).2‖ ≤ sdgCB J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ * ‖p.2‖ := by
  have hs := (Classical.choose_spec (sdg_tr2_small J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)).2
  obtain ⟨b, v⟩ := p
  refine sdg_bound_of_hom (fun b v => ((b, v) : ((ScBanach.const ℂ).prod SE) 0) ∈ OG)
    (fun b v => (TR2 (b, v)).2) (fun b v t h => ScSplicing.core_smul _ h t)
    (fun b v t h => sdg_tr2_smul J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ h t)
    (sdgρB_pos J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) (fun b v _ hb hv => ?_) b v hp hb
  exact hs b v (hb.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))

end Bound

end GWMemoir
