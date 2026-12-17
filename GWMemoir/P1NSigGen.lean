import GWMemoir.P1NP312Aut

/-!
# Detection of stabilization points at general points of the main sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.1 (p. 63: the
stabilization points) and Proposition 3.12 (p. 69), for Theorem 1.12 with genus `0`, three
marked points and `Q = ℙ¹ = S²`.

`GWMemoir.P1NP312Sig` shows, for the stabilization point `σ = e₁` of the main sphere of
`twoSpheres`, that for a section `η` of small norm vanishing at `σ` the map
`W = exp_{u₀}(η)` takes the value `σ` on the main sphere only at `σ`.  Here the same argument is
run at any point `z₀` of the main sphere with

* `z₀ ≠ e₂`, `‖ψ(z₀)‖ ≤ 4` (the contraction argument in the chart `ψ` at `-e₂`), and
* `‖φ(z₀)‖ ≥ 2` (the estimate `‖φ ∘ W‖ < 2` on `‖φ‖ < 1`, in the chart `φ` at `e₂`),

(`P1NSGPt z₀`; for `z₀ ≠ ±e₂` the first two follow from `|χ(z₀)| ≥ 1`, `p1nsg_pt_of_chi`).  The
radius does not depend on `z₀`, so the detection holds at once for every family of such points,
with one radius.  The points `e₀, e₁` (the stabilization points `σ₁, σ₂` of the charts at `D₁₂₃`)
qualify, and the statements of `GWMemoir.P1NP312Sig` are the instances at `e₁`.

## Main statements

* `P1NSGPt`, `p1nsg_pt_of_chi`, `p1nsg_pt_pt0`, `p1nsg_pt_pt1`;
* `P1NSGDet L η σ`: `exp_{u₀}(η)` takes the value `σ_l` on the main sphere exactly at `σ_l`;
* **`p1nsg_exists_sig`**: one `r > 0` such that for every `η` represented by `v` with
  `‖v‖ < r` and every admissible `z₀` with `η(z₀) = 0`, `W(z) = z₀` only for `z = z₀`;
  **`p1nsg_exists_det`**: the same for a family `σ`, as `P1NSGDet`;
* `P1NSGSig`, **`p1nsg_exists_sigRad`**: the chart-level statement on `E_{u₀}`;
* **`p1nsg_gl_sig`**, **`p1nsg_mapSa_at`**, **`p1nsg_mapSa_sig`**, **`p1nsg_map0_sig`**: the
  glued maps over `a ≠ 0` and the object maps, with `Ψ_a(z₀) = nodeSa_mob (nodeSa_c a) z₀`;
  the family forms `p1nsg_map0_det`, `p1nsg_mapSa_det`;
* the instances: `p1nsg_exists_sig_pt1`, `p1nsg_gl_sig_pt1`, `p1nsg_mapSa_sig_pt1`,
  `p1nsg_map0_sig_pt1`, `p1nsg_exists_sigRad_pt1` (the statements of `GWMemoir.P1NP312Sig` and
  `p1np_exists_sigRad`), and at `σ₁ = e₀`, `σ₂ = e₁`: `p1nsgD`, `p1nsg_exists_det_D123`,
  `p1nsg_mapSa_det_D123` (over `a ≠ 0` the images are `Ψ_a(e₀) = e₀`, `Ψ_a(e₁) = -e₂`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-- The chart of `S²` at `e₂`. -/
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- The chart of `S²` at `-e₂`. -/
local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

/-! ## 1. Admissible points -/

/-- **A point of the main sphere admissible for detection**: `z₀ ≠ e₂`, `‖ψ(z₀)‖ ≤ 4` and
`‖φ(z₀)‖ ≥ 2`, for the charts `φ`, `ψ` of `S²` at `e₂`, `-e₂`. -/
def P1NSGPt (z₀ : S2) : Prop :=
  z₀ ≠ pt 2 ∧ ‖ψm z₀‖ ≤ 4 ∧ 2 ≤ ‖φp z₀‖

/-- A point `z₀ ≠ ±e₂` with `|χ(z₀)| ≥ 1` is admissible (then `‖ψ(z₀)‖ ≤ 2`). -/
lemma p1nsg_pt_of_chi {z₀ : S2} (h2 : z₀ ≠ pt 2) (hm : z₀ ≠ -pt 2)
    (h : 1 ≤ ‖nodeU_chart z₀‖) : P1NSGPt z₀ := by
  have hφ : 2 ≤ ‖φp z₀‖ := by rw [p1ng_norm_phi hm]; linarith
  refine ⟨h2, ?_, hφ⟩
  have hm' := p1ngA_norm_mul h2 hm
  nlinarith [norm_nonneg (ψm z₀)]

/-- `e₀` is admissible (`χ(e₀) = 1`). -/
lemma p1nsg_pt_pt0 : P1NSGPt (pt 0) :=
  p1nsg_pt_of_chi (fun h => absurd (pt_injective h) (by decide)) (pt_ne_neg 0)
    (by rw [nodeU_chart_pt0, norm_one])

/-- `e₁` is admissible (`χ(e₁) = i`). -/
lemma p1nsg_pt_pt1 : P1NSGPt (pt 1) :=
  p1nsg_pt_of_chi p1np_pt1_ne_pt2 (pt_ne_neg 1)
    (by rw [nodeU_chart_pt1, Complex.norm_I])

/-! ## 2. Detection on the main sphere over `a = 0` -/

/-- **Detection of a family of points**: the map `exp_{u₀}(η)` takes the value `σ_l` on the main
sphere exactly at `σ_l`. -/
def P1NSGDet (L : LocalAddition E2 S2) (η : Section E2 twoSpheres) {ι : Type*} (σ : ι → S2) :
    Prop :=
  ∀ l (z : S2), p1NPre L η (Sum.inl z) = σ l ↔ z = σ l

/-- `exp_{u₀}(η)` fixes the points of the main sphere where `η` vanishes. -/
lemma p1nsg_pre_of_zero (L : LocalAddition E2 S2) {η : Section E2 twoSpheres} {z₀ : S2}
    (h : η (Sum.inl z₀) = 0) : p1NPre L η (Sum.inl z₀) = z₀ := by
  change L.ex ⟨p1NFold (Sum.inl z₀), η (Sum.inl z₀)⟩ = z₀
  rw [h]
  exact L.ex_zero _

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hA in
/-- **A point of the main sphere where the section vanishes is determined by the map**, for an
atlas whose necks start at `s₀ ≥ 0`: there is `r > 0` such that for every continuous section
`η` along `u₀` represented by `v` with `‖v‖ < r` and every admissible `z₀` with `η(z₀) = 0`,
the map `exp_{u₀}(η)` takes the value `z₀` on the main sphere only at `z₀`.  The radius does
not depend on `z₀`. -/
theorem p1nsg_exists_sig (hs0 : ∀ j, 0 ≤ A.s0 j) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ z₀ : S2, P1NSGPt z₀ → η (Sum.inl z₀) = 0 →
      ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = z₀ → z = z₀ := by
  obtain ⟨r₁, hr₁, hfar⟩ := p1np_exists_far4 hA δ h0 hmono hs0 (ε := 1 / 2) (by norm_num)
  obtain ⟨r₂, hr₂, hcl⟩ := p1nf_exists_close hA δ h0 hmono
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun η v hc hrep hv z₀ hP hσ z hz => ?_⟩
  obtain ⟨hP2, hPψ, hPφ⟩ := hP
  have hf := hfar η v hc hrep (hv.trans_le (min_le_left _ _))
  have hclo := hcl η v hc hrep (hv.trans_le (min_le_right _ _))
  set W : S2 → S2 := fun y : S2 => p1NPre p1NLoc η (Sum.inl y) with hW
  have hW1 : W z₀ = z₀ := p1nsg_pre_of_zero p1NLoc hσ
  by_cases hin : z ≠ pt 2 ∧ ‖ψm z‖ ≤ 4
  · set x : E2 := ψm z with hx
    set x₁ : E2 := ψm z₀ with hx₁
    have hxs : x ∈ closedBall (0 : E2) 4 := mem_closedBall_zero_iff.2 hin.2
    have hx₁s : x₁ ∈ closedBall (0 : E2) 4 := mem_closedBall_zero_iff.2 hPψ
    have hVx : p1ngV W x = x₁ := by
      change ψm (W ((ψm).symm (ψm z))) = _
      rw [p1ngA_symm_psi hin.1]
      change ψm (p1NPre p1NLoc η (Sum.inl z)) = _
      rw [hz]
    have hVx₁ : p1ngV W x₁ = x₁ := by
      change ψm (W ((ψm).symm (ψm z₀))) = _
      rw [p1ngA_symm_psi hP2, hW1]
    have hder : ∀ y ∈ closedBall (0 : E2) 4,
        HasFDerivWithinAt (fun y => p1ngV W y - y)
          (fderiv ℝ (p1ngV W) y - ContinuousLinearMap.id ℝ E2) (closedBall (0 : E2) 4) y :=
      fun y hy => (((hf y (mem_closedBall_zero_iff.1 hy)).2.2.1.hasFDerivAt).sub
        (hasFDerivAt_id y)).hasFDerivWithinAt
    have hbd : ∀ y ∈ closedBall (0 : E2) 4,
        ‖fderiv ℝ (p1ngV W) y - ContinuousLinearMap.id ℝ E2‖ ≤ 1 / 2 :=
      fun y hy => (hf y (mem_closedBall_zero_iff.1 hy)).2.2.2.le
    have hL := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd
      (convex_closedBall (0 : E2) 4) hx₁s hxs
    simp only [hVx, hVx₁, sub_self] at hL
    have hL' : ‖x₁ - x‖ ≤ 1 / 2 * ‖x - x₁‖ := by
      have e : x₁ - x - 0 = x₁ - x := sub_zero _
      simpa [e] using hL
    rw [norm_sub_rev x₁ x] at hL'
    have hxx : x = x₁ := by
      have : ‖x - x₁‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    have := congrArg (ψm).symm hxx
    rwa [hx, hx₁, p1ngA_symm_psi hin.1, p1ngA_symm_psi hP2] at this
  · exfalso
    have hφ : z ≠ -pt 2 ∧ ‖φp z‖ < 1 := by
      by_cases hz2 : z = pt 2
      · rw [hz2, p1ng_phi_pt2, norm_zero]
        exact ⟨pt_ne_neg 2, one_pos⟩
      · have h4 : 4 < ‖ψm z‖ := by
          by_contra hc'
          exact hin ⟨hz2, not_lt.1 hc'⟩
        have hzm : z ≠ -pt 2 := fun h => by
          rw [h, p1ngA_chart_self, norm_zero] at h4
          linarith
        refine ⟨hzm, ?_⟩
        have hm := p1ngA_norm_mul hz2 hzm
        by_contra hc'
        rw [not_lt] at hc'
        nlinarith [norm_nonneg (ψm z)]
    have h1 := (hclo (Sum.inl z) (inl_mem_p1nfC.2 ⟨hφ.1, by linarith [hφ.2]⟩)).2
    rw [hz, p1NFold_inl] at h1
    have h2 := norm_sub_norm_le (φp z₀) (φp z)
    linarith [hφ.2]

include hA in
/-- **Detection of a family of points with one radius**: for every family `σ` of admissible
points of the main sphere (finite or not, distinct or not) and every `η` as in
`p1nsg_exists_sig` vanishing at all `σ_l`, `P1NSGDet p1NLoc η σ`. -/
theorem p1nsg_exists_det (hs0 : ∀ j, 0 ≤ A.s0 j) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ {ι : Type*} (σ : ι → S2), (∀ l, P1NSGPt (σ l)) → (∀ l, η (Sum.inl (σ l)) = 0) →
      P1NSGDet p1NLoc η σ := by
  obtain ⟨r, hr, h⟩ := p1nsg_exists_sig hA δ h0 hmono hs0
  refine ⟨r, hr, fun η v hc hrep hv ι σ hP hσ l z => ⟨h η v hc hrep hv (σ l) (hP l) (hσ l) z,
    fun e => ?_⟩⟩
  rw [e]
  exact p1nsg_pre_of_zero p1NLoc (hσ l)

/-! ## 3. The chart-level statement on `E_{u₀}` -/

variable (hD : P1NDense hA δ h0 hmono)

/-- **Detection of `σ` by the maps of the chart of radius `r`**: for `x ∈ E_{u₀}` with
`‖x‖ < r` whose section `η_x` vanishes at all `σ_l`, `P1NSGDet p1NLoc η_x σ`. -/
def P1NSGSig {ι : Type*} (σ : ι → S2) (r : ℝ) : Prop :=
  ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
    (∀ l, p1NEta hA δ h0 hmono hD x (Sum.inl (σ l)) = 0) →
    P1NSGDet p1NLoc (p1NEta hA δ h0 hmono hD x) σ

/-- **`P1NSGSig` holds for a small radius, for all admissible families at once**, for an atlas
whose necks start at `s₀ ≥ 0`. -/
theorem p1nsg_exists_sigRad (hs0 : ∀ j, 0 ≤ A.s0 j) :
    ∃ r > 0, ∀ {ι : Type*} (σ : ι → S2), (∀ l, P1NSGPt (σ l)) →
      P1NSGSig hA δ h0 hmono hD σ r := by
  obtain ⟨r, hr, h⟩ := p1nsg_exists_det hA δ h0 hmono hs0
  refine ⟨r, hr, fun σ hP x hx hσ => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  exact h _ x.1 hc hrep hx σ hP hσ

/-- **The radius of `P1NPSig` is an instance**: `P1NPSig r` follows from `P1NSGSig` for the
one-point family `e₁` (the sections `η_x` vanish at `e₁`). -/
theorem p1nsg_P1NPSig_of {r : ℝ} (h : P1NSGSig hA δ h0 hmono hD (fun _ : Unit => (pt 1 : S2)) r) :
    P1NPSig hA δ h0 hmono hD r := fun x hx z hz =>
  (h x hx (fun _ => (p1NEta_spec hA δ h0 hmono hD x).2.2.2) () z).1 hz

/-- **`p1np_exists_sigRad` as an instance** of `p1nsg_exists_sigRad`. -/
theorem p1nsg_exists_sigRad_pt1 (hs0 : ∀ j, 0 ≤ A.s0 j) :
    ∃ r > 0, P1NPSig hA δ h0 hmono hD r := by
  obtain ⟨r, hr, h⟩ := p1nsg_exists_sigRad hA δ h0 hmono hD hs0
  exact ⟨r, hr, p1nsg_P1NPSig_of hA δ h0 hmono hD (h _ fun _ => p1nsg_pt_pt1)⟩

/-! ## 4. The glued maps over `a ≠ 0` and the object maps -/

section Glued

variable {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2} {d : ℝ} {β : ℝ → ℝ} {a : ℂ}

/-- **The glued map takes the value `z₀` only at `z₀`**, for `‖φ(z₀)‖ ≥ 2`, `0 < |a| < 1/2`,
a section `η` with the reading `ζ` at the node (`P1NGluNeck 1 d η ζ`), if `exp_{u₀}(η)` takes
the value `z₀` on the main sphere only at `z₀`. -/
theorem p1nsg_gl_sig (hβ : IsCutoff β) (hN : P1NGluNeck 1 d η ζ) (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) {z₀ : S2} (hφ : 2 ≤ ‖φp z₀‖)
    (hsig : ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = z₀ → z = z₀) {z : S2}
    (hz : p1NGl β a (p1NPre p1NLoc η) z = z₀) : z = z₀ := by
  by_cases hn : z ≠ -pt 2 ∧ ‖φp z‖ < 1
  · exfalso
    rw [p1NGl_eq_neck p1NLoc_affine hN β a hn.1 hn.2] at hz
    have h1 := congrArg (fun y => ‖φp y‖) hz
    simp only [p1ng_phi_symm] at h1
    obtain ⟨hb0, hb1⟩ := p1np_b_mem hβ (glLength a) (nodeU_chart z)
    have h2 := norm_add_le (nodeSec_b β (glLength a) (nodeU_chart z) • φp z)
      (nodeSec_G β a ζ z)
    have h3 : ‖nodeSec_b β (glLength a) (nodeU_chart z) • φp z‖ ≤ ‖φp z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
      exact mul_le_of_le_one_left (norm_nonneg _) hb1
    have h4 := p1np_norm_G_lt hβ hN.small a z
    linarith [hn.2]
  · refine hsig z ?_
    rw [← hz]
    refine (p1NGl_of_far hβ a _ ?_).symm
    by_cases hzm : z = -pt 2
    · exact Or.inl hzm
    · refine Or.inr (lt_of_lt_of_le (p1ng_small_of p1nf_small ha0 ha) ?_)
      by_contra hc
      exact hn ⟨hzm, not_le.1 hc⟩

/-- **The glued map at `Ψ_a(z₀)`**: `w(Ψ_a(z₀)) = M_c(exp_{u₀}(η)(z₀, main))` for
`‖φ(z₀)‖ ≥ 2`, with `Ψ_a(z₀) = nodeSa_mob (nodeSa_c a) z₀`. -/
theorem p1nsg_mapSa_at (L : LocalAddition E2 S2) (hβ : IsCutoff β) (c : p1Conf3) (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (η : Section E2 twoSpheres) {z₀ : S2} (hφ : 2 ≤ ‖φp z₀‖) :
    p1NMapSa L c β a η (nodeSa_mob (nodeSa_c a) z₀) = p1NMap0 L c η (Sum.inl z₀) := by
  change p1Mob c (p1NGl β a (p1NPre L η)
    (nodeSa_mobInv (nodeSa_c a) (nodeSa_mob (nodeSa_c a) z₀))) = _
  rw [p1ng_mobInv_eq ha0 ha rfl, p1NGl_of_far hβ a _ (Or.inr ?_)]
  · rfl
  · have := p1ng_small_of p1nf_small ha0 ha
    linarith

/-- **The map over `a ≠ 0` takes the value `M_c(z₀)` only at `Ψ_a(z₀)`**, under the hypotheses
of `p1nsg_gl_sig`. -/
theorem p1nsg_mapSa_sig (hβ : IsCutoff β) (hN : P1NGluNeck 1 d η ζ) (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) {z₀ : S2} (hφ : 2 ≤ ‖φp z₀‖)
    (hsig : ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = z₀ → z = z₀) (c : p1Conf3) {y : S2}
    (hy : p1NMapSa p1NLoc c β a η y = p1Mob c z₀) : y = nodeSa_mob (nodeSa_c a) z₀ := by
  have h1 : p1NGl β a (p1NPre p1NLoc η) (nodeSa_mobInv (nodeSa_c a) y) = z₀ :=
    p1Mob_injective c hy
  have h2 := p1nsg_gl_sig hβ hN ha0 ha hφ hsig h1
  rw [← h2]
  exact (nodeSa_mob_mobInv (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) y).symm

/-- **The map over `a = 0` takes the value `M_c(z₀)` on the main sphere only at `z₀`**. -/
theorem p1nsg_map0_sig {z₀ : S2} (hsig : ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = z₀ → z = z₀)
    (c : p1Conf3) {z : S2} (hz : p1NMap0 p1NLoc c η (Sum.inl z) = p1Mob c z₀) : z = z₀ :=
  hsig z (p1Mob_injective c hz)

/-- **Family form over `a = 0`**: `M_c ∘ exp_{u₀}(η)` takes the value `M_c(σ_l)` on the main
sphere exactly at `σ_l`. -/
theorem p1nsg_map0_det {ι : Type*} {σ : ι → S2} (h : P1NSGDet p1NLoc η σ) (c : p1Conf3) (l : ι)
    (z : S2) : p1NMap0 p1NLoc c η (Sum.inl z) = p1Mob c (σ l) ↔ z = σ l :=
  ⟨fun hz => (h l z).1 (p1Mob_injective c hz), fun e => by
    change p1Mob c (p1NPre p1NLoc η (Sum.inl z)) = _
    rw [(h l z).2 e]⟩

/-- **Family form over `a ≠ 0`**: the map `M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` takes the value
`M_c(σ_l)` exactly at `Ψ_a(σ_l)`. -/
theorem p1nsg_mapSa_det (hβ : IsCutoff β) (hN : P1NGluNeck 1 d η ζ) (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) {ι : Type*} {σ : ι → S2} (hP : ∀ l, P1NSGPt (σ l))
    (h : P1NSGDet p1NLoc η σ) (c : p1Conf3) (l : ι) (y : S2) :
    p1NMapSa p1NLoc c β a η y = p1Mob c (σ l) ↔ y = nodeSa_mob (nodeSa_c a) (σ l) := by
  refine ⟨p1nsg_mapSa_sig hβ hN ha0 ha (hP l).2.2 (fun z => (h l z).1) c, fun e => ?_⟩
  rw [e, p1nsg_mapSa_at p1NLoc hβ c ha0 ha η (hP l).2.2]
  exact (p1nsg_map0_det h c l (σ l)).2 rfl

/-! ### The instances at `e₁` -/

/-- **`p1np_gl_sig` as an instance** of `p1nsg_gl_sig` at `z₀ = e₁`. -/
theorem p1nsg_gl_sig_pt1 (hβ : IsCutoff β) (hN : P1NGluNeck 1 d η ζ) (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (hsig : ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = pt 1 → z = pt 1)
    {z : S2} (hz : p1NGl β a (p1NPre p1NLoc η) z = pt 1) : z = pt 1 :=
  p1nsg_gl_sig hβ hN ha0 ha p1nsg_pt_pt1.2.2 hsig hz

/-- **`p1np_mapSa_sig` as an instance** of `p1nsg_mapSa_sig` at `z₀ = e₁`
(`Ψ_a(e₁) = -e₂`). -/
theorem p1nsg_mapSa_sig_pt1 (hβ : IsCutoff β) (hN : P1NGluNeck 1 d η ζ) (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (hsig : ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = pt 1 → z = pt 1)
    (c : p1Conf3) {y : S2} (hy : p1NMapSa p1NLoc c β a η y = p1Pt c 1) : y = -pt 2 := by
  rw [← p1Mob_eval] at hy
  rw [p1nsg_mapSa_sig hβ hN ha0 ha p1nsg_pt_pt1.2.2 hsig c hy]
  exact nodeSa_mob_pt1

/-- **`p1np_map0_sig` as an instance** of `p1nsg_map0_sig` at `z₀ = e₁`. -/
theorem p1nsg_map0_sig_pt1 (hsig : ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = pt 1 → z = pt 1)
    (c : p1Conf3) {z : S2} (hz : p1NMap0 p1NLoc c η (Sum.inl z) = p1Pt c 1) : z = pt 1 :=
  p1nsg_map0_sig hsig c (hz.trans (p1Mob_eval c 1).symm)

end Glued

include hA in
/-- **`p1np_exists_sig` as an instance** of `p1nsg_exists_sig` at `z₀ = e₁`. -/
theorem p1nsg_exists_sig_pt1 (hs0 : ∀ j, 0 ≤ A.s0 j) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      η (Sum.inl (pt 1)) = 0 →
      ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = pt 1 → z = pt 1 := by
  obtain ⟨r, hr, h⟩ := p1nsg_exists_sig hA δ h0 hmono hs0
  exact ⟨r, hr, fun η v hc hrep hv hσ => h η v hc hrep hv (pt 1) p1nsg_pt_pt1 hσ⟩

/-! ## 5. The stabilization points `σ₁ = e₀`, `σ₂ = e₁` of the charts at `D₁₂₃` -/

/-- The stabilization points `σ₁ = e₀`, `σ₂ = e₁` on the main sphere. -/
def p1nsgD : Fin 2 → S2 := ![pt 0, pt 1]

lemma p1nsgD_pt : ∀ l, P1NSGPt (p1nsgD l) := by
  intro l
  fin_cases l
  · exact p1nsg_pt_pt0
  · exact p1nsg_pt_pt1

lemma p1nsgD_injective : Injective p1nsgD := by
  intro l l' h
  fin_cases l <;> fin_cases l'
  · rfl
  · exact absurd (pt_injective h) (by decide)
  · exact absurd (pt_injective h) (by decide)
  · rfl

include hA in
/-- **Detection of `σ₁ = e₀`, `σ₂ = e₁` with one radius**: for `η` of small norm vanishing at
`e₀` and `e₁`, `exp_{u₀}(η)` takes the value `e_l` on the main sphere exactly at `e_l`. -/
theorem p1nsg_exists_det_D123 (hs0 : ∀ j, 0 ≤ A.s0 j) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      η (Sum.inl (pt 0)) = 0 → η (Sum.inl (pt 1)) = 0 → P1NSGDet p1NLoc η p1nsgD := by
  obtain ⟨r, hr, h⟩ := p1nsg_exists_det hA δ h0 hmono hs0
  refine ⟨r, hr, fun η v hc hrep hv h0' h1' => h η v hc hrep hv p1nsgD p1nsgD_pt ?_⟩
  intro l
  fin_cases l
  · exact h0'
  · exact h1'

/-- `Ψ_a` fixes `e₀`. -/
lemma p1nsg_mob_pt0 {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    nodeSa_mob (nodeSa_c a) (pt 0) = pt 0 :=
  nodeSa_Psi_marked ha0 ha 0

/-- **Over `a ≠ 0`, at `σ₁ = e₀`, `σ₂ = e₁`**: the map `M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` takes the
value `M_c(e₀)` exactly at `e₀ = Ψ_a(e₀)` and the value `M_c(e₁)` exactly at `-e₂ = Ψ_a(e₁)`. -/
theorem p1nsg_mapSa_det_D123 {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2} {d : ℝ}
    {β : ℝ → ℝ} {a : ℂ} (hβ : IsCutoff β) (hN : P1NGluNeck 1 d η ζ) (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (h : P1NSGDet p1NLoc η p1nsgD) (c : p1Conf3) (y : S2) :
    (p1NMapSa p1NLoc c β a η y = p1Mob c (pt 0) ↔ y = pt 0) ∧
      (p1NMapSa p1NLoc c β a η y = p1Mob c (pt 1) ↔ y = -pt 2) := by
  have e0 := p1nsg_mapSa_det hβ hN ha0 ha p1nsgD_pt h c 0 y
  have e1 := p1nsg_mapSa_det hβ hN ha0 ha p1nsgD_pt h c 1 y
  change _ ↔ y = nodeSa_mob (nodeSa_c a) (pt 0) at e0
  change _ ↔ y = nodeSa_mob (nodeSa_c a) (pt 1) at e1
  rw [p1nsg_mob_pt0 ha0 ha] at e0
  rw [nodeSa_mob_pt1] at e1
  exact ⟨e0, e1⟩

end GWMemoir
