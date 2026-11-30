import GWMemoir.SaDiskLowHQBound
import GWMemoir.SaDiskGenQ

/-!
# The family of the disks shrunk by less than 1 on `O''_q`, target `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(pp. 69–74) and Theorem 2.57 (p. 58), at the constant map `u ≡ q` from two spheres joined at a
node into a finite-dimensional manifold `Q`, read in the chart at `q` (`GWMemoir.SaQFam`).

This is `GWMemoir.SaDiskGenQ` for the disk structure `D''` which shrinks the disks of `D` by
`h_x > 0` at `x` and by `h_y > 0` at `y`, with the node pairs read through the weights of
`GWMemoir.SaDiskLowPair` (`GWMemoir.SaDiskLowHCore`); there is no condition on `h_x + h_y`.
The condition `‖v‖ < r_q / (K + 1)` of `O_q` is carried across by the linear bounds of
`GWMemoir.SaDiskLowHQBound`, on a smaller ball.

* `sdlwQCoreSet`, `sdlwQ_isScRetract`: the set
  `O''_q = {(a'', v') ∈ O'' : |a''| < ρ_B, ‖v'‖ < r''}`, `r'' = r_q / ((K + 1)(C_B + 1))`, an
  sc-smooth retract.
* `sdlwQFwdDom`: the points `(a, v)` of `O_q` with `|a| < sdgεF`, `|α_h(a)| < min(ρ, ρ_B)` and
  `‖η'(a, v)‖ < r''`, an open set; **`sdlwQFwdDom_of_small`**: it contains every such point with
  `|a| < ρ_F` and `‖v‖ < r'' / (C_F + 1)`.
* `sdlwQFwd`, `sdlwQBwd`: the change of parameters and its inverse;
  **`sdlwQFwd_isScDiffeoOn`**: an sc-diffeomorphism from `sdlwQFwdDom` onto `O''_q`.
* `sdlwQFwd_ne`: for `a ≠ 0` the change of parameters moves `a`.
* **`sdlwQUnif`**: the uniformizer `{1} ⋉ O''_q → saQCat`,
  `(a'', v') ↦ ⊕_{A_h(a'')} exp_u(η_{ζ(a'', v')})` into `Q`; fully faithful and injective on
  objects.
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

/-! ## 1. The set `O''_q` and the domain of the change of parameters -/

section Core

variable (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "TR" => sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
local notation "ρB" => sdlwρB J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
local notation "CB" => sdlwCB J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ

/-- **The radius of `O''_q`**: `r'' = r_q / ((K + 1)(C_B + 1))`. -/
def sdlwQRad : ℝ := saQRad (E := E) q / (CB + 1)

lemma sdlwQRad_pos : 0 < sdlwQRad q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0 :=
  div_pos (saQRad_pos (E := E) q)
    (by linarith [sdlwCB_nonneg J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ])

local notation "rQ" => sdlwQRad q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0

/-- The ball `|a''| < ρ_B`, `‖v'‖ < r''` of `ℂ ⊕ H^{3,δ₀}_c`. -/
def sdlwQBall : Set (((ScBanach.const ℂ).prod SE) 0) := {p | ‖p.1‖ < ρB ∧ ‖p.2‖ < rQ}

lemma isOpen_sdlwQBall : IsOpen (sdlwQBall q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0) :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

/-- **The set `O''_q`**: the points of the core `O''` of the disks `D''` in the ball
`|a''| < ρ_B`, `‖v'‖ < r''`. -/
def sdlwQCoreSet : Set (((ScBanach.const ℂ).prod SE) 0) :=
  (sdlwSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ).core ∩
    sdlwQBall q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0

/-- **`O''_q` is an sc-smooth retract** (Proposition 2.3.1 (1)): an open subset of the core. -/
theorem sdlwQ_isScRetract :
    IsScRetract ((ScBanach.const ℂ).prod SE) (univ ×ˢ univ)
      (sdlwQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0) :=
  proposition_2_3_1_one
    (sdlwSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ).isScRetract_core
    (isOpen_sdlwQBall q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0)

/-- The point `(0, 0)` of `O''_q`. -/
def sdlwQCore0 : sdlwQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0 :=
  ⟨0, (sdlwCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ).2, by
    refine ⟨?_, ?_⟩
    · change ‖(0 : ((ScBanach.const ℂ).prod SE) 0).1‖ < ρB
      rw [Prod.fst_zero, norm_zero]
      exact sdlwρB_pos J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
    · change ‖(0 : ((ScBanach.const ℂ).prod SE) 0).2‖ < rQ
      rw [Prod.snd_zero, norm_zero]
      exact sdlwQRad_pos q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0⟩

/-- **`O''_q` as an M-polyfold** (one chart, on `ULift`). -/
abbrev sdlwQPoly :
    MPolyfold (ULift.{1} (sdlwQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0)) :=
  saUPolyR (sdlwQ_isScRetract q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0)
    (sdlwQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0)

/-- **The domain of the change of parameters** in `O_q`: `|a| < sdgεF`,
`|α_h(a)| < min(ρ, ρ_B)` and `‖η'(a, v)‖ < r''`. -/
def sdlwQFwdDom : Set (ULift.{1} OQ) :=
  {x | (‖x.down.1.1‖ < sdgεF hG hx hy ∧ ‖sdgκ hx hy x.down.1.1‖ < min (sdgRho hG hx hy) ρB) ∧
    ‖(TR x.down.1).2‖ < rQ}

lemma isOpen_sdlwQFwdDom : IsOpen (sdlwQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0) := by
  have hc : Continuous fun x : ULift.{1} OQ => x.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  have hc1 : Continuous fun x : ULift.{1} OQ => x.down.1.1 := continuous_fst.comp hc
  have hs : IsOpen {x : ULift.{1} OQ | ‖x.down.1.1‖ < sdgεF hG hx hy} :=
    isOpen_lt (continuous_norm.comp hc1) continuous_const
  have hκ : ContinuousOn (fun x : ULift.{1} OQ => ‖sdgκ hx hy x.down.1.1‖)
      {x : ULift.{1} OQ | ‖x.down.1.1‖ < sdgεF hG hx hy} := by
    refine continuous_norm.comp_continuousOn ?_
    refine ((h257_contDiffOn_α (sdl_h hx0 hy0)).continuousOn.comp hc1.continuousOn) ?_
    intro x hxD
    exact (hxD : ‖x.down.1.1‖ < _).trans_le (sdgεF_le_ρ hG)
  have h1 := hκ.isOpen_inter_preimage hs (isOpen_Iio (a := min (sdgRho hG hx hy) ρB))
  have hT : ContinuousOn (fun x : ULift.{1} OQ => ‖(TR x.down.1).2‖)
      ({x : ULift.{1} OQ | ‖x.down.1.1‖ < sdgεF hG hx hy} ∩
        (fun x : ULift.{1} OQ => ‖sdgκ hx hy x.down.1.1‖) ⁻¹'
          Iio (min (sdgRho hG hx hy) ρB)) := by
    refine continuous_norm.comp_continuousOn (continuous_snd.comp_continuousOn ?_)
    refine (sdl_isScSmooth_tr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
      0).continuousOn_base.comp hc.continuousOn ?_
    intro x hxD
    exact (hxD.1 : ‖x.down.1.1‖ < _).trans_le (sdgεF_le_rho hG)
  exact hT.isOpen_inter_preimage h1 (isOpen_Iio (a := rQ))

/-- **The domain contains a ball** (by the forward bound `‖η'(a, v)‖ ≤ C_F ‖v‖`): every point
of `O_q` with `|a| < sdgεF`, `|a| < ρ_F`, `|α_h(a)| < min(ρ, ρ_B)` and
`‖v‖ < r'' / (C_F + 1)`. -/
theorem sdlwQFwdDom_of_small {x : ULift.{1} OQ} (ha : ‖x.down.1.1‖ < sdgεF hG hx hy)
    (hκ : ‖sdgκ hx hy x.down.1.1‖ < min (sdgRho hG hx hy) ρB)
    (hF : ‖x.down.1.1‖ < sdlwρF J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)
    (hv : ‖x.down.1.2‖ < rQ / (sdlwCF J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ + 1)) :
    x ∈ sdlwQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0 :=
  ⟨⟨ha, hκ⟩, (sdlw_tr_norm_le J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hF _).trans_lt
    (sdg_mul_lt_of_lt_div (sdlwCF_nonneg J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)
      (norm_nonneg _) hv)⟩

end Core

/-! ## 2. The change of parameters -/

section Trans

variable {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {hx hy : ℝ} {hx0 : 0 < hx} {hy0 : 0 < hy}

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "OGQ" => sdlwQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0
local notation "FD" => sdlwQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0
local notation "TR" => sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
local notation "TR2" => sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
local notation "ρB" => sdlwρB J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
local notation "rQ" => sdlwQRad q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0

lemma sdlwQFwd_mem {x : ULift.{1} OQ} (hxD : x ∈ FD) : TR x.down.1 ∈ OGQ :=
  ⟨sdlwTr_mem x.down.2.1 hxD.1.1 (lt_min_iff.1 hxD.1.2).1, (lt_min_iff.1 hxD.1.2).2, hxD.2⟩

/-- **The ball condition carried back**: `‖ζ(a'', v')‖ ≤ C_B ‖v'‖ < r_q / (K + 1)` on
`O''_q`. -/
lemma sdlwQBwd_ball (y : ULift.{1} OGQ) : ‖(TR2 y.down.1).2‖ < saQRad (E := E) q :=
  (sdlw_tr2_norm_le J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ y.down.2.1 y.down.2.2.1).trans_lt
    (sdg_mul_lt_of_lt_div (sdlwCB_nonneg J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)
      (norm_nonneg _) y.down.2.2.2)

open scoped Classical in
variable (hx0 hy0) in
/-- **The change of parameters** `(a, v) ↦ (α_h(a), η'(a, v))` from `sdlwQFwdDom` to `O''_q`
(with the value `(0, 0)` elsewhere). -/
def sdlwQFwd (x : ULift.{1} OQ) : ULift.{1} OGQ :=
  if hxD : x ∈ FD then ULift.up ⟨TR x.down.1, sdlwQFwd_mem hxD⟩
  else ULift.up (sdlwQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0)

variable (hx0 hy0) in
/-- **The inverse change of parameters** `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` from `O''_q` to
`O_q`. -/
def sdlwQBwd (y : ULift.{1} OGQ) : ULift.{1} OQ :=
  ULift.up ⟨TR2 y.down.1, (sdlwTr2_mem y.down.2.1).1, sdlwQBwd_ball y⟩

lemma sdlwQFwd_of_mem {x : ULift.{1} OQ} (hxD : x ∈ FD) :
    (sdlwQFwd hx0 hy0 x).down.1 = TR x.down.1 := by
  simp only [sdlwQFwd, dif_pos hxD]

lemma sdlwQBwd_mem (y : ULift.{1} OGQ) : sdlwQBwd hx0 hy0 y ∈ FD := by
  obtain ⟨-, h1, h2⟩ := sdlwTr2_mem y.down.2.1
  have hb : ‖y.down.1.1‖ < sdgε2 hG hx hy := y.down.2.1.1
  have e : sdgκ hx hy (TR2 y.down.1).1 = y.down.1.1 := sdl_κ_A hG hx0 hy0 hb
  refine ⟨⟨h1, lt_min h2 ?_⟩, ?_⟩
  · change ‖sdgκ hx hy (TR2 y.down.1).1‖ < ρB
    rw [e]
    exact y.down.2.2.1
  · change ‖(TR (TR2 y.down.1)).2‖ < rQ
    rw [sdlw_tr_tr2_core J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ y.down.2.1]
    exact y.down.2.2.2

lemma sdlwQBwd_sdlwQFwd {x : ULift.{1} OQ} (hxD : x ∈ FD) :
    sdlwQBwd hx0 hy0 (sdlwQFwd hx0 hy0 x) = x := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  change TR2 (sdlwQFwd hx0 hy0 x).down.1 = x.down.1
  rw [sdlwQFwd_of_mem hxD]
  exact sdlw_tr2_tr_core J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ x.down.2.1 hxD.1.1
    (lt_min_iff.1 hxD.1.2).1

lemma sdlwQFwd_sdlwQBwd (y : ULift.{1} OGQ) : sdlwQFwd hx0 hy0 (sdlwQBwd hx0 hy0 y) = y := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [sdlwQFwd_of_mem (sdlwQBwd_mem y)]
  exact sdlw_tr_tr2_core J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ y.down.2.1

lemma sdlwQBwd_injective : Injective (sdlwQBwd (q := q) (J := J) (hsm := hsm) (G := G) (h0 := h0)
    (hmono := hmono) (hA := hA) (hδ := hδ) (hδ0 := hδ0) (hG := hG) (hβ := hβ) hx0 hy0) :=
  fun y y' e => by
  rw [← sdlwQFwd_sdlwQBwd y, ← sdlwQFwd_sdlwQBwd y', e]

theorem sdlwQFwd_image : sdlwQFwd hx0 hy0 '' FD = (univ : Set (ULift.{1} OGQ)) :=
  eq_univ_of_forall fun y => ⟨sdlwQBwd hx0 hy0 y, sdlwQBwd_mem y, sdlwQFwd_sdlwQBwd y⟩

theorem sdlwQBwd_image : sdlwQBwd hx0 hy0 '' univ = FD := by
  refine Subset.antisymm ?_ fun x hxD => ⟨sdlwQFwd hx0 hy0 x, mem_univ _, sdlwQBwd_sdlwQFwd hxD⟩
  rintro _ ⟨y, -, rfl⟩
  exact sdlwQBwd_mem y

/-- **The change of parameters is an sc-diffeomorphism** from `sdlwQFwdDom ⊂ O_q` onto `O''_q`,
with inverse `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` (Theorem 2.57 for the change of disks and
for the change back). -/
theorem sdlwQFwd_isScDiffeoOn :
    (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (sdlwQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0) (sdlwQFwd hx0 hy0)
        (sdlwQBwd hx0 hy0) FD univ := by
  refine ⟨?_, ?_, mapsTo_univ _ _, fun y _ => sdlwQBwd_mem y, fun x hxD => sdlwQBwd_sdlwQFwd hxD,
    fun y _ => sdlwQFwd_sdlwQBwd y⟩
  · refine saC_isScSmoothOn_retract _ _ _ _
      (isOpen_sdlwQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0) isScDomain_linFamU
      (sdl_isScSmooth_tr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) (fun x hxD => ?_)
      fun x hxD => sdlwQFwd_of_mem hxD
    exact (hxD.1.1.trans_le (sdgεF_le_rho hG) : _)
  · refine saC_isScSmoothOn_retract _ _ _ _ isOpen_univ isScDomain_linFamU
      (sdlw_isScSmooth_tr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) (fun y _ => ?_)
      fun _ _ => rfl
    change ‖y.down.1.1‖ < sdgRho hG hy hx
    exact y.down.2.2.1.trans_le (sdlwρB_le J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)

/-- **The transition moves the parameter**: for `a ≠ 0`, `α_h(a) ≠ a`. -/
theorem sdlwQFwd_ne {x : ULift.{1} OQ} (hxD : x ∈ FD) (ha : x.down.1.1 ≠ 0) :
    (sdlwQFwd hx0 hy0 x).down.1.1 ≠ x.down.1.1 := by
  rw [sdlwQFwd_of_mem hxD]
  intro e
  have hlen := sdl_len hG hx0 hy0 ha (hxD.1.1.trans_le (sdgεF_le_rho hG))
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
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {hx hy : ℝ} (hx0 : 0 < hx)
  (hy0 : 0 < hy)

local notation "OGQ" => sdlwQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0
local notation "CQ" => saQCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

/-- The functor `{1} ⋉ O''_q → C`, `(a'', v') ↦ ⊕_{A_h(a'')} exp_u(η_ζ)` into `Q`. -/
def sdlwQFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} OGQ) _ trivAct) (CQ).toGroupoidStr :=
  letI := trivAct (Q := OGQ)
  { obj := fun x => saQObjC h1 (sdlwQBwd hx0 hy0 x).down
    mor := fun p => (CQ).toGroupoidStr.unit (saQObjC h1 (sdlwQBwd hx0 hy0 p.2).down)
    src_mor := fun _ => (CQ).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (CQ).toGroupoidStr.tgt_unit _
    mor_comp := fun x y e => by
      have e' : x.2 = y.2 := e
      change (CQ).toGroupoidStr.unit (saQObjC h1 (sdlwQBwd hx0 hy0 y.2).down) =
        (CQ).toGroupoidStr.comp
          ((CQ).toGroupoidStr.unit (saQObjC h1 (sdlwQBwd hx0 hy0 x.2).down))
          ((CQ).toGroupoidStr.unit (saQObjC h1 (sdlwQBwd hx0 hy0 y.2).down))
      rw [e']
      exact ((CQ).toGroupoidStr.unit_comp_of_eq ((CQ).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

lemma sdlwQObj_injective {x x' : ULift.{1} OGQ}
    (e : saQObjC (om := om) h1 (sdlwQBwd hx0 hy0 x).down =
      saQObjC h1 (sdlwQBwd hx0 hy0 x').down) : x = x' :=
  sdlwQBwd_injective (hx0 := hx0) (hy0 := hy0) (ULift.ext _ _ (saQObjC_injective h1 e))

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer of the disks with unequal scalings** on `O''_q` (Definition 3.9 for the
disk structure `D''`, target `Q`): `G = {1}`,
`Ψ''(a'', v') = ⊕_{A_h(a'')} exp_u(η_{ζ(a'', v')})`; fully faithful and injective on
objects. -/
def sdlwQUnif : (CQ).Uniformizer where
  O := ULift.{1} OGQ
  P := sdlwQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (sdlwQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0).isScSmoothMap_id
  functor := sdlwQFunctor hx0 hy0
  injective_obj x x' e := sdlwQObj_injective hx0 hy0 e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := sdlwQObj_injective hx0 hy0
      (hs.symm.trans ((saQCat_src_eq_tgt h1 φ).trans ht))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (CQ).toGroupoidStr.unit (saQObjC h1 (sdlwQBwd hx0 hy0 x).down) = φ
    rw [saQCat_mor_eq_unit h1 φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem sdlwQUnif_obj (x : ULift.{1} OGQ) :
    (sdlwQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0).obj x =
      saQObjC h1 (sdlwQBwd hx0 hy0 x).down := rfl

end Unif

end GWMemoir
