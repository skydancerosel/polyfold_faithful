import GWMemoir.SaDiskGenQBound
import GWMemoir.SaQShrink

/-!
# The family of the disks with unequal scalings on `O''_q`, target `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(pp. 69–74) and Theorem 2.57 (p. 58), at the constant map `u ≡ q` from two spheres joined at a
node into a finite-dimensional manifold `Q`, read in the chart at `q` (`GWMemoir.SaQFam`).

The disk structure `D''` shrinks the disks of `D` by `h_x ≥ 1` at `x` and by `h_y ≥ 1` at `y`
(`GWMemoir.SaCoreGen`).  The change of parameters `(a, v) ↦ (α_h(a), η'(a, v))` changes the
section, so the condition `‖v‖ < r_q / (K + 1)` of `O_q` is carried across by the linear bound
`‖ζ(a'', v')‖ ≤ C_B ‖v'‖` of the inverse (`GWMemoir.sdg_tr2_norm_le`), on a smaller ball.

* `sdgQCoreSet`, `sdgQ_isScRetract`: the set
  `O''_q = {(a'', v') ∈ O'' : |a''| < ρ_B, ‖v'‖ < r''}`, `r'' = r_q / ((K + 1)(C_B + 1))`, an
  sc-smooth retract; its inverse transitions `ζ(a'', v')` lie in `‖ζ‖ < r_q / (K + 1)`.
* `sdgQFwdDom`: the points `(a, v)` of `O_q` with `|a| < sdgεF`, `|α_h(a)| < min(ρ, ρ_B)` and
  `‖η'(a, v)‖ < r''`, an open set; **`sdgQFwdDom_of_small`**: by the forward bound
  `‖η'(a, v)‖ ≤ C_F ‖v‖` it contains every such point with `|a| < ρ_F` and
  `‖v‖ < r'' / (C_F + 1)`.
* `sdgQFwd`, `sdgQBwd`: `(a, v) ↦ (α_h(a), η'(a, v))` from `sdgQFwdDom` onto `O''_q`, and
  `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` back; **`sdgQFwd_isScDiffeoOn`**: an
  sc-diffeomorphism.
* `sdgQFwd_ne`: for `a ≠ 0` the change of parameters moves `a`.
* **`sdgQUnif`**: the uniformizer `{1} ⋉ O''_q → saQCat`,
  `(a'', v') ↦ ⊕_{A_h(a'')} exp_u(η_{ζ(a'', v')})` into `Q`; fully faithful and injective on
  objects.

## Reading

As for `Q = E` (`GWMemoir.SaCoreGen`), the object over `(a'', v')` is taken, in its isomorphism
class, as the representative `⊕_{A_h(a'')} exp_u(η_ζ)` on `S_{A_h(a'')}`; the bound on `ζ` is
what places it among the stable maps of `saQCat`, whose sections stay in the chart at `q`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck Trans257

/-- `C s < R` for `0 ≤ s < R / (C + 1)`, `C ≥ 0`. -/
lemma sdg_mul_lt_of_lt_div {C R s : ℝ} (hC : 0 ≤ C) (hs0 : 0 ≤ s) (hs : s < R / (C + 1)) :
    C * s < R := by
  have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < C + 1)).1 hs
  nlinarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The set `O''_q` and the domain of the change of parameters -/

section Core

variable (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {hx hy : ℝ} (hx1 : 1 ≤ hx) (hy1 : 1 ≤ hy)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "TR" => sdgTr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
local notation "ρB" => sdgρB J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
local notation "CB" => sdgCB J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ

/-- **The radius of `O''_q`**: `r'' = r_q / ((K + 1)(C_B + 1))`. -/
def sdgQRad : ℝ := saQRad (E := E) q / (CB + 1)

lemma sdgQRad_pos : 0 < sdgQRad q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1 :=
  div_pos (saQRad_pos (E := E) q)
    (by linarith [sdgCB_nonneg J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ])

local notation "rQ" => sdgQRad q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1

/-- The ball `|a''| < ρ_B`, `‖v'‖ < r''` of `ℂ ⊕ H^{3,δ₀}_c`. -/
def sdgQBall : Set (((ScBanach.const ℂ).prod SE) 0) := {p | ‖p.1‖ < ρB ∧ ‖p.2‖ < rQ}

lemma isOpen_sdgQBall : IsOpen (sdgQBall q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1) :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

/-- **The set `O''_q`**: the points of the core `O''` of the disks `D''` in the ball
`|a''| < ρ_B`, `‖v'‖ < r''`. -/
def sdgQCoreSet : Set (((ScBanach.const ℂ).prod SE) 0) :=
  (sdgSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ).core ∩
    sdgQBall q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1

/-- **`O''_q` is an sc-smooth retract** (Proposition 2.3.1 (1)): an open subset of the core. -/
theorem sdgQ_isScRetract :
    IsScRetract ((ScBanach.const ℂ).prod SE) (univ ×ˢ univ)
      (sdgQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1) :=
  proposition_2_3_1_one
    (sdgSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ).isScRetract_core
    (isOpen_sdgQBall q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1)

/-- The point `(0, 0)` of `O''_q`. -/
def sdgQCore0 : sdgQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1 :=
  ⟨0, (sdgCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ).2, by
    refine ⟨?_, ?_⟩
    · change ‖(0 : ((ScBanach.const ℂ).prod SE) 0).1‖ < ρB
      rw [Prod.fst_zero, norm_zero]
      exact sdgρB_pos J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
    · change ‖(0 : ((ScBanach.const ℂ).prod SE) 0).2‖ < rQ
      rw [Prod.snd_zero, norm_zero]
      exact sdgQRad_pos q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1⟩

/-- **`O''_q` as an M-polyfold** (one chart, on `ULift`). -/
abbrev sdgQPoly :
    MPolyfold (ULift.{1} (sdgQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1)) :=
  saUPolyR (sdgQ_isScRetract q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1)
    (sdgQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1)

/-- **The domain of the change of parameters** in `O_q`: `|a| < sdgεF`,
`|α_h(a)| < min(ρ, ρ_B)` and `‖η'(a, v)‖ < r''`. -/
def sdgQFwdDom : Set (ULift.{1} OQ) :=
  {x | (‖x.down.1.1‖ < sdgεF hG hx hy ∧ ‖sdgκ hx hy x.down.1.1‖ < min (sdgRho hG hx hy) ρB) ∧
    ‖(TR x.down.1).2‖ < rQ}

lemma isOpen_sdgQFwdDom : IsOpen (sdgQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1) := by
  have hc : Continuous fun x : ULift.{1} OQ => x.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  have hc1 : Continuous fun x : ULift.{1} OQ => x.down.1.1 := continuous_fst.comp hc
  have hs : IsOpen {x : ULift.{1} OQ | ‖x.down.1.1‖ < sdgεF hG hx hy} :=
    isOpen_lt (continuous_norm.comp hc1) continuous_const
  have hκ : ContinuousOn (fun x : ULift.{1} OQ => ‖sdgκ hx hy x.down.1.1‖)
      {x : ULift.{1} OQ | ‖x.down.1.1‖ < sdgεF hG hx hy} := by
    refine continuous_norm.comp_continuousOn ?_
    refine ((h257_contDiffOn_α (sdg_h hx1 hy1)).continuousOn.comp hc1.continuousOn) ?_
    intro x hxD
    exact (hxD : ‖x.down.1.1‖ < _).trans_le (sdgεF_le_ρ hG)
  have h1 := hκ.isOpen_inter_preimage hs (isOpen_Iio (a := min (sdgRho hG hx hy) ρB))
  have hT : ContinuousOn (fun x : ULift.{1} OQ => ‖(TR x.down.1).2‖)
      ({x : ULift.{1} OQ | ‖x.down.1.1‖ < sdgεF hG hx hy} ∩
        (fun x : ULift.{1} OQ => ‖sdgκ hx hy x.down.1.1‖) ⁻¹'
          Iio (min (sdgRho hG hx hy) ρB)) := by
    refine continuous_norm.comp_continuousOn (continuous_snd.comp_continuousOn ?_)
    refine (sdg_isScSmooth_tr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
      0).continuousOn_base.comp hc.continuousOn ?_
    intro x hxD
    exact (hxD.1 : ‖x.down.1.1‖ < _).trans_le (sdgεF_le_rho hG)
  exact hT.isOpen_inter_preimage h1 (isOpen_Iio (a := rQ))

/-- **The domain contains a ball** (by the forward bound `‖η'(a, v)‖ ≤ C_F ‖v‖`): every point
of `O_q` with `|a| < sdgεF`, `|a| < ρ_F`, `|α_h(a)| < min(ρ, ρ_B)` and
`‖v‖ < r'' / (C_F + 1)`. -/
theorem sdgQFwdDom_of_small {x : ULift.{1} OQ} (ha : ‖x.down.1.1‖ < sdgεF hG hx hy)
    (hκ : ‖sdgκ hx hy x.down.1.1‖ < min (sdgRho hG hx hy) ρB)
    (hF : ‖x.down.1.1‖ < sdgρF J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)
    (hv : ‖x.down.1.2‖ < rQ / (sdgCF J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ + 1)) :
    x ∈ sdgQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1 :=
  ⟨⟨ha, hκ⟩, (sdg_tr_norm_le J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ hF _).trans_lt
    (sdg_mul_lt_of_lt_div (sdgCF_nonneg J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)
      (norm_nonneg _) hv)⟩

end Core

/-! ## 2. The change of parameters -/

section Trans

variable {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {hx hy : ℝ} {hx1 : 1 ≤ hx} {hy1 : 1 ≤ hy}

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "OGQ" => sdgQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1
local notation "FD" => sdgQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1
local notation "TR" => sdgTr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
local notation "TR2" => sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
local notation "ρB" => sdgρB J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
local notation "rQ" => sdgQRad q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1

lemma sdgQFwd_mem {x : ULift.{1} OQ} (hxD : x ∈ FD) : TR x.down.1 ∈ OGQ :=
  ⟨sdgTr_mem x.down.2.1 hxD.1.1 (lt_min_iff.1 hxD.1.2).1, (lt_min_iff.1 hxD.1.2).2, hxD.2⟩

/-- **The ball condition carried back**: `‖ζ(a'', v')‖ ≤ C_B ‖v'‖ < r_q / (K + 1)` on
`O''_q`. -/
lemma sdgQBwd_ball (y : ULift.{1} OGQ) : ‖(TR2 y.down.1).2‖ < saQRad (E := E) q :=
  (sdg_tr2_norm_le J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ y.down.2.1 y.down.2.2.1).trans_lt
    (sdg_mul_lt_of_lt_div (sdgCB_nonneg J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)
      (norm_nonneg _) y.down.2.2.2)

open scoped Classical in
variable (hx1 hy1) in
/-- **The change of parameters** `(a, v) ↦ (α_h(a), η'(a, v))` from `sdgQFwdDom` to `O''_q`
(with the value `(0, 0)` elsewhere). -/
def sdgQFwd (x : ULift.{1} OQ) : ULift.{1} OGQ :=
  if hxD : x ∈ FD then ULift.up ⟨TR x.down.1, sdgQFwd_mem hxD⟩
  else ULift.up (sdgQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1)

variable (hx1 hy1) in
/-- **The inverse change of parameters** `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` from `O''_q` to
`O_q`. -/
def sdgQBwd (y : ULift.{1} OGQ) : ULift.{1} OQ :=
  ULift.up ⟨TR2 y.down.1, (sdgTr2_mem y.down.2.1).1, sdgQBwd_ball y⟩

lemma sdgQFwd_of_mem {x : ULift.{1} OQ} (hxD : x ∈ FD) :
    (sdgQFwd hx1 hy1 x).down.1 = TR x.down.1 := by
  simp only [sdgQFwd, dif_pos hxD]

lemma sdgQBwd_mem (y : ULift.{1} OGQ) : sdgQBwd hx1 hy1 y ∈ FD := by
  obtain ⟨-, h1, h2⟩ := sdgTr2_mem y.down.2.1
  have hb : ‖y.down.1.1‖ < sdgε2 hG hx hy := y.down.2.1.1
  have e : sdgκ hx hy (TR2 y.down.1).1 = y.down.1.1 := sdg_κ_A hG hx1 hy1 hb
  refine ⟨⟨h1, lt_min h2 ?_⟩, ?_⟩
  · change ‖sdgκ hx hy (TR2 y.down.1).1‖ < ρB
    rw [e]
    exact y.down.2.2.1
  · change ‖(TR (TR2 y.down.1)).2‖ < rQ
    rw [sdg_tr_tr2_core J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ y.down.2.1]
    exact y.down.2.2.2

lemma sdgQBwd_sdgQFwd {x : ULift.{1} OQ} (hxD : x ∈ FD) :
    sdgQBwd hx1 hy1 (sdgQFwd hx1 hy1 x) = x := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  change TR2 (sdgQFwd hx1 hy1 x).down.1 = x.down.1
  rw [sdgQFwd_of_mem hxD]
  exact sdg_tr2_tr_core J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ x.down.2.1 hxD.1.1
    (lt_min_iff.1 hxD.1.2).1

lemma sdgQFwd_sdgQBwd (y : ULift.{1} OGQ) : sdgQFwd hx1 hy1 (sdgQBwd hx1 hy1 y) = y := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [sdgQFwd_of_mem (sdgQBwd_mem y)]
  exact sdg_tr_tr2_core J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ y.down.2.1

lemma sdgQBwd_injective : Injective (sdgQBwd (q := q) (J := J) (hsm := hsm) (G := G) (h0 := h0)
    (hmono := hmono) (hA := hA) (hδ := hδ) (hδ0 := hδ0) (hG := hG) (hβ := hβ) hx1 hy1) :=
  fun y y' e => by
  rw [← sdgQFwd_sdgQBwd y, ← sdgQFwd_sdgQBwd y', e]

theorem sdgQFwd_image : sdgQFwd hx1 hy1 '' FD = (univ : Set (ULift.{1} OGQ)) :=
  eq_univ_of_forall fun y => ⟨sdgQBwd hx1 hy1 y, sdgQBwd_mem y, sdgQFwd_sdgQBwd y⟩

theorem sdgQBwd_image : sdgQBwd hx1 hy1 '' univ = FD := by
  refine Subset.antisymm ?_ fun x hxD => ⟨sdgQFwd hx1 hy1 x, mem_univ _, sdgQBwd_sdgQFwd hxD⟩
  rintro _ ⟨y, -, rfl⟩
  exact sdgQBwd_mem y

/-- **The change of parameters is an sc-diffeomorphism** from `sdgQFwdDom ⊂ O_q` onto `O''_q`,
with inverse `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` (Theorem 2.57 for the change of disks and
for the change back). -/
theorem sdgQFwd_isScDiffeoOn :
    (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (sdgQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1) (sdgQFwd hx1 hy1)
        (sdgQBwd hx1 hy1) FD univ := by
  refine ⟨?_, ?_, mapsTo_univ _ _, fun y _ => sdgQBwd_mem y, fun x hxD => sdgQBwd_sdgQFwd hxD,
    fun y _ => sdgQFwd_sdgQBwd y⟩
  · refine saC_isScSmoothOn_retract _ _ _ _
      (isOpen_sdgQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1) isScDomain_linFamU
      (sdg_isScSmooth_tr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) (fun x hxD => ?_)
      fun x hxD => sdgQFwd_of_mem hxD
    exact (hxD.1.1.trans_le (sdgεF_le_rho hG) : _)
  · refine saC_isScSmoothOn_retract _ _ _ _ isOpen_univ isScDomain_linFamU
      (sdg_isScSmooth_tr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) (fun y _ => ?_)
      fun _ _ => rfl
    change ‖y.down.1.1‖ < sdgRho hG hy hx
    exact y.down.2.2.1.trans_le (sdgρB_le J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)

/-- **The transition moves the parameter**: for `a ≠ 0`, `α_h(a) ≠ a`. -/
theorem sdgQFwd_ne {x : ULift.{1} OQ} (hxD : x ∈ FD) (ha : x.down.1.1 ≠ 0) :
    (sdgQFwd hx1 hy1 x).down.1.1 ≠ x.down.1.1 := by
  rw [sdgQFwd_of_mem hxD]
  intro e
  have hlen := sdg_len hG hx1 hy1 ha (hxD.1.1.trans_le (sdgεF_le_rho hG))
  change sdgκ hx hy x.down.1.1 = x.down.1.1 at e
  rw [e] at hlen
  linarith

end Trans

/-! ## 3. The uniformizer of the disks with unequal scalings on `O''_q` -/

section Unif

variable {om : SymplecticForm E Q} {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {hx hy : ℝ} (hx1 : 1 ≤ hx)
  (hy1 : 1 ≤ hy)

local notation "OGQ" => sdgQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1
local notation "CQ" => saQCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

/-- The functor `{1} ⋉ O''_q → C`, `(a'', v') ↦ ⊕_{A_h(a'')} exp_u(η_ζ)` into `Q`. -/
def sdgQFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} OGQ) _ trivAct) (CQ).toGroupoidStr :=
  letI := trivAct (Q := OGQ)
  { obj := fun x => saQObjC h1 (sdgQBwd hx1 hy1 x).down
    mor := fun p => (CQ).toGroupoidStr.unit (saQObjC h1 (sdgQBwd hx1 hy1 p.2).down)
    src_mor := fun _ => (CQ).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (CQ).toGroupoidStr.tgt_unit _
    mor_comp := fun x y e => by
      have e' : x.2 = y.2 := e
      change (CQ).toGroupoidStr.unit (saQObjC h1 (sdgQBwd hx1 hy1 y.2).down) =
        (CQ).toGroupoidStr.comp
          ((CQ).toGroupoidStr.unit (saQObjC h1 (sdgQBwd hx1 hy1 x.2).down))
          ((CQ).toGroupoidStr.unit (saQObjC h1 (sdgQBwd hx1 hy1 y.2).down))
      rw [e']
      exact ((CQ).toGroupoidStr.unit_comp_of_eq ((CQ).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

lemma sdgQObj_injective {x x' : ULift.{1} OGQ}
    (e : saQObjC (om := om) h1 (sdgQBwd hx1 hy1 x).down =
      saQObjC h1 (sdgQBwd hx1 hy1 x').down) : x = x' :=
  sdgQBwd_injective (hx1 := hx1) (hy1 := hy1) (ULift.ext _ _ (saQObjC_injective h1 e))

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer of the disks with unequal scalings** on `O''_q` (Definition 3.9 for the
disk structure `D''`, target `Q`): `G = {1}`,
`Ψ''(a'', v') = ⊕_{A_h(a'')} exp_u(η_{ζ(a'', v')})`; fully faithful and injective on
objects. -/
def sdgQUnif : (CQ).Uniformizer where
  O := ULift.{1} OGQ
  P := sdgQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (sdgQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1).isScSmoothMap_id
  functor := sdgQFunctor hx1 hy1
  injective_obj x x' e := sdgQObj_injective hx1 hy1 e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := sdgQObj_injective hx1 hy1
      (hs.symm.trans ((saQCat_src_eq_tgt h1 φ).trans ht))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (CQ).toGroupoidStr.unit (saQObjC h1 (sdgQBwd hx1 hy1 x).down) = φ
    rw [saQCat_mor_eq_unit h1 φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem sdgQUnif_obj (x : ULift.{1} OGQ) :
    (sdgQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1).obj x =
      saQObjC h1 (sdgQBwd hx1 hy1 x).down := rfl

end Unif

end GWMemoir
