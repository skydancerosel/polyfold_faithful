import GWMemoir.P1SmCRGen
import GWMemoir.P1Sm
import GWMemoir.P1HolSF
import GWMemoir.S2RegMain

/-!
# The Cauchy–Riemann section in the smooth chart `Conf₃ × H₀`: Propositions 4.7, 4.8, 4.23,
4.25 with index `6`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Propositions 4.7 (p. 102), 4.8 (p. 104), 4.23 (p. 118), 4.25 (p. 121) and Theorem 4.6 (p. 101),
for Theorem 1.12 (p. 9) with genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, on the
global smooth uniformizer `Ψ_sm(p, ξ) = M_p ∘ ex_id(ξ)` of `GWMemoir.P1Sm`,
`(p, ξ) ∈ Conf₃(S²) × (H₀ ∩ B_r)`.

## The section in the chart

`∂̄` is equivariant under the holomorphic automorphism `M_p` (`HolAutS2.dbar_aut`):

  `∂̄(M_p ∘ ex_id(ξ)) = dM_p ∘ Γ(ex_id ξ, id) ∘ f_id(ξ)`   (**`p1Sm_dbar_eq`**),

with `f_id(ξ) = Γ⁻¹ ∂̄ ex_id(ξ)` the section `s2Fu` at `u = id` (4.2).  So, with the fibre over
`Ψ_sm(p, ξ)` identified with the fibre `F_id` at `u = id` by `(dM_p ∘ Γ)⁻¹ ∘ ·`, the section reads
`(p, ξ) ↦ f_id(ξ)`, independent of `p`: on the ball `‖ξ‖ < s2Rad` it is represented by `s2F ξ`
(**`p1Sm_section_eq`**), and `∂̄(M_p ∘ ex_id ξ) = 0 ↔ s2F ξ = 0` there
(**`p1Sm_dbar_zero_iff`**).

## The chart representative

In a product chart of `Conf₃ × H₀` (a chart of the manifold `Conf₃(S²)`, modelled on
`E2 × E2 × E2`, times the identity of `H₀`) the model space is `(E2 × E2 × E2) ⊕ H₀`
(`p1SmX`) and the section is

  `p1SmF (c, ξ) = s2F ξ`  (`p1SmF_apply`),

`s2F ∘ P` with `P (c, ξ) = ξ ∈ H^{3,δ₀}_c(S², TS²)` (`GWMemoir.p1cP`).

* **`p1_s2F_lvl`**: `s2F` has `C^∞` level maps, is regularizing on the ball of radius
  `s2RegRad`, and has index `6` at its smooth points (`GWMemoir.S2RegMain`);
* **`p1SmF_lvl`**: the same for `p1SmF` on `p1SmDomF = {(c, ξ) | ‖ξ‖ < s2RegRad}`, index
  `6 + 6 − 6 = 6`: index `6` on the full section space, `H₀` of codimension `6`
  (`p1h0_finrank_quotient`), and the `6`-dimensional factor `E2 × E2 × E2`;
* **`p1SmF_props`**: Propositions 4.7, 4.23, 4.25 and 4.8 for `p1SmF` on `p1SmDomF` (`A = 0`, `H`
  the whole model space), index `6` at every smooth point;
* **`p1SmF_props_shift`**: the same for the section in the chart re-centred at a smooth point
  `e` (`x ↦ p1SmF(x + e)`, 2021 Definition 2.5.1) on any open `W ∋ 0` with `W + e ⊆ p1SmDomF`;
* `p1SmF_props_at`: the same at a smooth point `e ∈ p1SmDomF`, with `W = p1SmDomF − e`;
* **`p1SmF_props_witness`**: the hypotheses (atlas with discs in the charts, glue data, weights
  `δ_n = n + 1`) can be met.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The section at `M_p ∘ ex_id(ξ)` -/

section Section

/-- **`∂̄(M_p ∘ w) = dM_p ∘ ∂̄ w`** for every map `w` of `sphere3` into `S²`. -/
theorem p1Sm_dbar_mob (p : p1Conf3) (w : sphere3.S → S2) (y : sphere3.S) :
    sphere3.dbar jStd (p1Mob p ∘ w) y = ((p1MobAut p).d (w y)).comp (sphere3.dbar jStd w y) :=
  (p1MobAut p).dbar_aut w y

/-- **`∂̄(M_p ∘ ex_id(η)) = dM_p ∘ Γ ∘ f_id(η)`** at every point where the transport
`Γ(ex(y, η y), y)` is invertible. -/
theorem p1Sm_dbar_eq (p : p1Conf3) (η : Section E2 sphere3) (y : sphere3.S)
    (hU : IsUnit (ncM_localAddition.transport jStd (ncMU y) (η y))) :
    sphere3.dbar jStd (p1Mob p ∘ p1Ex η) y =
      ((p1MobAut p).d (p1Ex η y)).comp
        ((ncM_localAddition.transport jStd (ncMU y) (η y)).comp (s2Fu jStd ncMU η y)) := by
  rw [p1Sm_dbar_mob]
  congr 1
  set T := ncM_localAddition.transport jStd (ncMU y) (η y)
  change sphere3.dbar jStd (p1Ex η) y = T * (Ring.inverse T * sphere3.dbar jStd (p1Ex η) y)
  rw [← mul_assoc, Ring.mul_inverse_cancel T hU, one_mul]

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `M_p ∘ ex_id(ξ)` is `M_p ∘ p1Ex` of the continuous section of `ξ`. -/
lemma p1SmU_eq_ex (p : p1Conf3) (ξ : (p1H0 hA δ h0 hmono) 0) :
    p1SmU hA δ h0 hmono p ξ = p1Mob p ∘ p1Ex (p1H0Sec hA δ h0 hmono ξ.1) := rfl

/-- **The section in the smooth chart is `f_id(ξ)`, independent of `p`**: for `ξ ∈ H₀` with
`‖ξ‖ < s2Rad`, `s2F ξ` represents `f_id(η)`, `η` the continuous section of `ξ`, and
`∂̄(M_p ∘ ex_id ξ) = dM_p ∘ Γ ∘ f_id(η)` at every point, `Γ` invertible. -/
theorem p1Sm_section_eq (p : p1Conf3) {ξ : (p1H0 hA δ h0 hmono) 0}
    (hξ : ‖ξ‖ < s2Rad jStd A) :
    IsFormRep (s2Fu jStd ncMU (p1H0Sec hA δ h0 hmono ξ.1))
        (s2F jStd hA G δ h0 hmono ξ.1).1 ∧
      ∀ y : sphere3.S,
        IsUnit (ncM_localAddition.transport jStd (ncMU y) (p1H0Sec hA δ h0 hmono ξ.1 y)) ∧
        sphere3.dbar jStd (p1SmU hA δ h0 hmono p ξ) y =
          ((p1MobAut p).d (p1Ex (p1H0Sec hA δ h0 hmono ξ.1) y)).comp
            ((ncM_localAddition.transport jStd (ncMU y) (p1H0Sec hA δ h0 hmono ξ.1 y)).comp
              (s2Fu jStd ncMU (p1H0Sec hA δ h0 hmono ξ.1) y)) := by
  obtain ⟨hc, hr⟩ := p1H0Sec_spec hA δ h0 hmono ξ.1
  have hb : ξ.1 ∈ ball 0 (s2Rad jStd A) := by
    rw [mem_ball, dist_zero_right]; exact hξ
  refine ⟨s2F_rep_ball jStd hA G δ h0 hmono hc hb hr, fun y => ?_⟩
  have hU := p1h_isUnit_transport hA δ h0 hmono hc hb hr y
  exact ⟨hU, p1Sm_dbar_eq p _ y hU⟩

/-- **The zeros in the smooth chart**: for `ξ ∈ H₀` with `‖ξ‖ < s2Rad` and `f_id(η)` continuous
(`η` the continuous section of `ξ`), `M_p ∘ ex_id(ξ)` is holomorphic iff `s2F ξ = 0`. -/
theorem p1Sm_dbar_zero_iff (p : p1Conf3) {ξ : (p1H0 hA δ h0 hmono) 0}
    (hξ : ‖ξ‖ < s2Rad jStd A)
    (hcont : IsContForm ncMU (s2Fu jStd ncMU (p1H0Sec hA δ h0 hmono ξ.1))) :
    sphere3.dbar jStd (p1SmU hA δ h0 hmono p ξ) = 0 ↔ s2F jStd hA G δ h0 hmono ξ.1 = 0 := by
  obtain ⟨hc, hr⟩ := p1H0Sec_spec hA δ h0 hmono ξ.1
  have hb : ξ.1 ∈ ball 0 (s2Rad jStd A) := by
    rw [mem_ball, dist_zero_right]; exact hξ
  have key : sphere3.dbar jStd (p1SmU hA δ h0 hmono p ξ) = 0 ↔
      sphere3.dbar jStd (p1Ex (p1H0Sec hA δ h0 hmono ξ.1)) = 0 := by
    rw [p1SmU_eq_ex]
    constructor
    · intro h
      funext y
      have hy := congrFun h y
      rw [p1Sm_dbar_mob] at hy
      refine ContinuousLinearMap.ext fun v => ?_
      have hv := congrArg (fun L : E2 →L[ℝ] E2 => L v) hy
      simp only [ContinuousLinearMap.comp_apply] at hv
      rw [← (p1MobAut p).dinv_d (p1Ex (p1H0Sec hA δ h0 hmono ξ.1) y)
        (sphere3.dbar jStd (p1Ex (p1H0Sec hA δ h0 hmono ξ.1)) y v), hv]
      simp
    · intro h
      funext y
      rw [p1Sm_dbar_mob, h]
      exact ContinuousLinearMap.comp_zero _
  rw [key]
  exact ⟨fun h => p1_s2F_eq_zero_of_hol hA G δ h0 hmono hc hb hr h,
    fun h => p1_dbar_eq_zero_of_s2F hA G δ h0 hmono hc hb hr hcont h⟩

end Section

/-! ## 2. `s2F` on the ball of radius `s2RegRad` -/

section S2F

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **`s2F` has `C^∞` level maps, is regularizing on the ball of radius `s2RegRad`, and has
index `6` at the smooth points of the ball** (`0 < δ₀`). -/
theorem p1_s2F_lvl (hδ : 0 < δ 0) :
    P1cLvl (s2F jStd hA G δ h0 hmono) (ball 0 (s2RegRad A)) 6 := by
  refine ⟨mapsTo_level_s2F jStd hA G δ h0 hmono, contDiff_levelMap_s2F jStd hA G δ h0 hmono,
    fun m x hx hfx => (prop_4_7_s2F_reg hA G δ h0 hmono).2 m x hx hfx, fun x hs hx => ?_⟩
  rw [← ncLoc_derivOpAt (mapsTo_level_s2F jStd hA G δ h0 hmono)
    (contDiff_levelMap_s2F jStd hA G δ h0 hmono) isOpen_ball
    (isScSmooth_s2F_reg hA G δ h0 hmono) _ hx (mem_univ _) hs]
  exact s2_derivOpAt_reg hA G δ h0 hmono hδ hx hs

end S2F

/-! ## 3. The chart representative `(c, ξ) ↦ s2F ξ` -/

section Chart

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The model space of the product charts of `Conf₃ × H₀`**: `(E2 × E2 × E2) ⊕ H₀`. -/
abbrev p1SmX : ScBanach := p1cX (E2 × E2 × E2) (p1h0_isScSubspace hA δ h0 hmono)

lemma p1SmX_eq : p1SmX hA δ h0 hmono =
    (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono) := rfl

/-- `P (c, ξ) = ξ`. -/
abbrev p1SmP : ScOperator (p1SmX hA δ h0 hmono) (s2SecSc hA δ h0 hmono) :=
  p1cP (E2 × E2 × E2) (p1h0_isScSubspace hA δ h0 hmono)

/-- **The section in the product chart: `(c, ξ) ↦ s2F ξ`.** -/
def p1SmF : (p1SmX hA δ h0 hmono) 0 → (s2FibSc jStd hA δ h0 hmono) 0 :=
  s2F jStd hA G δ h0 hmono ∘ p1SmP hA δ h0 hmono 0

lemma p1SmF_apply (x : (p1SmX hA δ h0 hmono) 0) :
    p1SmF hA G δ h0 hmono x = s2F jStd hA G δ h0 hmono x.2.1 := rfl

/-- **The domain `{(c, ξ) | ‖ξ‖ < s2RegRad}`.** -/
def p1SmDomF : Set ((p1SmX hA δ h0 hmono) 0) := p1SmP hA δ h0 hmono 0 ⁻¹' ball 0 (s2RegRad A)

lemma mem_p1SmDomF {x : (p1SmX hA δ h0 hmono) 0} :
    x ∈ p1SmDomF hA δ h0 hmono ↔ ‖x.2‖ < s2RegRad A := by
  change x.2.1 ∈ ball 0 (s2RegRad A) ↔ _
  rw [mem_ball, dist_zero_right]
  rfl

lemma isOpen_p1SmDomF : IsOpen (p1SmDomF hA δ h0 hmono) :=
  isOpen_ball.preimage (p1SmP hA δ h0 hmono 0).continuous

lemma zero_mem_p1SmDomF : (0 : (p1SmX hA δ h0 hmono) 0) ∈ p1SmDomF hA δ h0 hmono := by
  change p1SmP hA δ h0 hmono 0 0 ∈ ball 0 (s2RegRad A)
  rw [map_zero]
  exact mem_ball_self (s2RegRad_pos A)

lemma p1Sm_finrank_V : finrank ℝ (E2 × E2 × E2) = 6 := by
  rw [finrank_prod, finrank_prod, finrank_euclideanSpace, Fintype.card_fin]

instance p1Sm_finiteDimensional_quot :
    FiniteDimensional ℝ ((s2SecSc hA δ h0 hmono) 0 ⧸ p1H0Sub hA δ h0 hmono) :=
  Module.finite_of_finrank_pos (by rw [p1h0_finrank_quotient]; norm_num)

/-- **`p1SmF` has `C^∞` level maps, is regularizing on `p1SmDomF`, and has index `6` at the smooth
points of `p1SmDomF`**: `6 + dim (E2 × E2 × E2) − codim H₀ = 6 + 6 − 6` (`0 < δ₀`). -/
theorem p1SmF_lvl (hδ : 0 < δ 0) : P1cLvl (p1SmF hA G δ h0 hmono) (p1SmDomF hA δ h0 hmono) 6 := by
  have h := (p1_s2F_lvl hA G δ h0 hmono hδ).comp (E2 × E2 × E2) (p1h0_isScSubspace hA δ h0 hmono)
  rw [p1Sm_finrank_V, p1h0_finrank_quotient] at h
  norm_num at h
  exact h

/-- **Memoir Propositions 4.7, 4.23, 4.25 and 4.8 in the smooth chart `Conf₃ × H₀`**: the
section `(c, ξ) ↦ s2F ξ` is sc-smooth and regularizing on `p1SmDomF`, satisfies Propositions 4.23
and 4.25 there (`A = 0`, `H` the model space) and Proposition 4.8, and its linearization at every
smooth point of `p1SmDomF` is sc-Fredholm of index `6` (Theorem 4.6: `2n(1 − g) + 2c₁(A) + 6g − 6 +
2k = 2 + 4 − 6 + 6`), for `0 < δ₀`. -/
theorem p1SmF_props (hδ : 0 < δ 0) :
    ∃ hgs : IsScSmooth (p1SmDomF hA δ h0 hmono) (p1SmF hA G δ h0 hmono),
      Prop_4_7 (p1SmDomF hA δ h0 hmono) (p1SmF hA G δ h0 hmono) ∧
      Prop_4_23 (p1SmDomF hA δ h0 hmono) (p1SmF hA G δ h0 hmono) ⊥ ⊤ hgs ∧
      Prop_4_25 (p1SmDomF hA δ h0 hmono) (p1SmF hA G δ h0 hmono) ⊥ ⊤ ∧
      Prop_4_8 (p1SmDomF hA δ h0 hmono) (p1SmF hA G δ h0 hmono) ∧
      ∀ (x : (p1SmX hA δ h0 hmono) 1)
        (hx : x ∈ (p1SmX hA δ h0 hmono).lvlSet (p1SmDomF hA δ h0 hmono) 1)
        (hs : x ∈ (p1SmX hA δ h0 hmono).smoothLvl 1),
        IsScFredholm (derivOpAt hgs hx hs) ∧ scIndex (derivOpAt hgs hx hs) = 6 :=
  (p1SmF_lvl hA G δ h0 hmono hδ).props (isOpen_p1SmDomF hA δ h0 hmono)
    (zero_mem_p1SmDomF hA δ h0 hmono)

/-- **The four propositions in the chart re-centred at a smooth point `e`**: for `e` smooth and
`W` open with `0 ∈ W` and `W + e ⊆ p1SmDomF`, the section `x ↦ p1SmF(x + e)` satisfies Propositions
4.7, 4.23, 4.25 and 4.8 on `W`, with index `6` at every smooth point of `W` (`0 < δ₀`). -/
theorem p1SmF_props_shift (hδ : 0 < δ 0) {e : (p1SmX hA δ h0 hmono) 0}
    (he : e ∈ (p1SmX hA δ h0 hmono).smooth) {W : Set ((p1SmX hA δ h0 hmono) 0)} (hW : IsOpen W)
    (h0W : (0 : (p1SmX hA δ h0 hmono) 0) ∈ W) (hWU : ∀ v ∈ W, v + e ∈ p1SmDomF hA δ h0 hmono) :
    ∃ hgs : IsScSmooth W (ncMap_shift (p1SmF hA G δ h0 hmono) e),
      Prop_4_7 W (ncMap_shift (p1SmF hA G δ h0 hmono) e) ∧
      Prop_4_23 W (ncMap_shift (p1SmF hA G δ h0 hmono) e) ⊥ ⊤ hgs ∧
      Prop_4_25 W (ncMap_shift (p1SmF hA G δ h0 hmono) e) ⊥ ⊤ ∧
      Prop_4_8 W (ncMap_shift (p1SmF hA G δ h0 hmono) e) ∧
      ∀ (x : (p1SmX hA δ h0 hmono) 1) (hx : x ∈ (p1SmX hA δ h0 hmono).lvlSet W 1)
        (hs : x ∈ (p1SmX hA δ h0 hmono).smoothLvl 1),
        IsScFredholm (derivOpAt hgs hx hs) ∧ scIndex (derivOpAt hgs hx hs) = 6 :=
  (((p1SmF_lvl hA G δ h0 hmono hδ).shift he).mono hWU).props hW h0W

/-- **The four propositions at a smooth point `e` of `p1SmDomF`**, in the chart re-centred at
`e`, on `W = p1SmDomF − e` (`0 < δ₀`). -/
theorem p1SmF_props_at (hδ : 0 < δ 0) {e : (p1SmX hA δ h0 hmono) 0}
    (he : e ∈ (p1SmX hA δ h0 hmono).smooth) (heU : e ∈ p1SmDomF hA δ h0 hmono) :
    ∃ hgs : IsScSmooth ((· + e) ⁻¹' p1SmDomF hA δ h0 hmono)
        (ncMap_shift (p1SmF hA G δ h0 hmono) e),
      Prop_4_7 ((· + e) ⁻¹' p1SmDomF hA δ h0 hmono) (ncMap_shift (p1SmF hA G δ h0 hmono) e) ∧
      Prop_4_23 ((· + e) ⁻¹' p1SmDomF hA δ h0 hmono)
        (ncMap_shift (p1SmF hA G δ h0 hmono) e) ⊥ ⊤ hgs ∧
      Prop_4_25 ((· + e) ⁻¹' p1SmDomF hA δ h0 hmono)
        (ncMap_shift (p1SmF hA G δ h0 hmono) e) ⊥ ⊤ ∧
      Prop_4_8 ((· + e) ⁻¹' p1SmDomF hA δ h0 hmono) (ncMap_shift (p1SmF hA G δ h0 hmono) e) ∧
      ∀ (x : (p1SmX hA δ h0 hmono) 1)
        (hx : x ∈ (p1SmX hA δ h0 hmono).lvlSet ((· + e) ⁻¹' p1SmDomF hA δ h0 hmono) 1)
        (hs : x ∈ (p1SmX hA δ h0 hmono).smoothLvl 1),
        IsScFredholm (derivOpAt hgs hx hs) ∧ scIndex (derivOpAt hgs hx hs) = 6 :=
  p1SmF_props_shift hA G δ h0 hmono hδ he
    ((isOpen_p1SmDomF hA δ h0 hmono).preimage (continuous_add_const e))
    (by simpa only [mem_preimage, zero_add] using heU) fun _ hv => hv

/-- **The hypotheses can be met**: an atlas with discs in the charts and glue data exist, and with
`δ_n = n + 1` the conclusions of `p1SmF_props` hold. -/
theorem p1SmF_props_witness :
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A) (G : GlueData A),
      0 < s2RegRad A ∧
      ∃ hgs : IsScSmooth (p1SmDomF hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)
          (p1SmF hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono),
        Prop_4_7 (p1SmDomF hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)
          (p1SmF hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ∧
        Prop_4_23 (p1SmDomF hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)
          (p1SmF hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ⊥ ⊤ hgs ∧
        Prop_4_25 (p1SmDomF hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)
          (p1SmF hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ⊥ ⊤ ∧
        Prop_4_8 (p1SmDomF hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)
          (p1SmF hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ∧
        ∀ (x : (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1)
          (hx : x ∈ (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).lvlSet
            (p1SmDomF hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1)
          (hs : x ∈ (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).smoothLvl 1),
          IsScFredholm (derivOpAt hgs hx hs) ∧ scIndex (derivOpAt hgs hx hs) = 6 := by
  obtain ⟨A, hA⟩ := ncM_discsInCharts_atlas
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hδ : 0 < s2EtaW8 0 := by norm_num [s2EtaW8]
  exact ⟨A, hA, G, s2RegRad_pos A, p1SmF_props hA G _ _ _ hδ⟩

end Chart

end GWMemoir
