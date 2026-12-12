import GWMemoir.P1NCTModel

/-!
# The filled section of a ghost-bubble chart: patching data and Propositions 4.7, 4.23, 4.25

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118) and 4.25 (p. 121), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`,
for the filled section `f̃ = p1ncbFill e` of the chart of a stratum `D_{ij}`
(`GWMemoir.P1NCBBlk`), `e` a smooth point, written as `f̃(a, x) = S_a x + N(x) + c(a)`
(`GWMemoir.p1ncbFill_eq`).

## The patching data (`GWMemoir.P1NCTAbs`)

* the ambient space `Ē` = the blocks at `u₀`, `ι = p1ncrIota`;
* the first model: `qF` (the section of the identity of `S²` for the atlas `B` of the discs on
  the main sphere and the local addition `p1NLoc`) on the ball of radius `qRegRad`,
  `R₁ = p1ncbRS` (`η ↦ (1 − χ₄) η`), `Q₁ = p1nctQ1` (`ξ ↦ (1 − χ₄) ξ`), `S₁ = p1ncrS1`;
* the second model: the family `T_a = glueFam` of the constant map near the node,
  `e₂ = e`, `R₂ = p1ncrR2 = χ₄ Γ⁻¹`, `Q₂ = p1ncrQ2 = χ₄ Γ⁻¹`, `S₂ = p1ncrS2 = χ₃ Γ`,
  `c₂ = T₀ e`;
* the partition `S₁ R₁ + S₂ R₂ = ι` (`GWMemoir.p1ncr_partition`);
* the domain `{|a| < a₀} × {‖x‖ < p1nctRad}`, `p1nctRad ≤ p1ncbRad` chosen so that `R₁` maps it
  into the ball of radius `qRegRad`, where Proposition 4.7 holds for `qF`
  (`GWMemoir.p1nct_prop_4_7_qF`).

## The hypotheses

* `P1NCTQFred`: the linearization of `qF` at the smooth points of the ball of radius `qRegRad`
  is sc-Fredholm (Proposition 4.23 (1) for `qF` with the local addition `p1NLoc`);
* `P1NCTI1 e`: `qF(R₁ x) = Q₁ f̃(a, x) + K₁ x` on the domain, for an sc⁺-operator `K₁`;
* `P1NCTI2 e`: `T_a(e + R₂ x) = Q₂ f̃(a, x) + K₂ x + T₀ e` on the domain, for an sc⁺-operator
  `K₂`.

## Main results

* `p1nctData`: the patching data under these hypotheses;
* **`p1nct_core`**: `P1NCFCore … f̃ (d + 2)` on the domain, when moreover the operators
  `S_a + D N(x)` on level `0` are Fredholm of index `d` at the smooth points of the domain;
* **`p1nct_I1_of`**, **`p1nct_I2_of`**: the identities follow from their restrictions to
  `a = 0` and from the statements on the part of the gluing parameter, `Q₁ Θ⁺(T_a − T₀)(…) = 0`
  (`P1NCTGlue1`) and `Q₂ Θ⁺(T_a − T₀)(e + Θ⁻ x) = (T_a − T₀)(e + R₂ x)` (`P1NCTGlue2`);
* `p1nct_glue1_zero`, `p1nct_glue2_zero`: the latter two hold on `a = 0`;
  `p1nct_I1_centre`, `p1nct_I2_centre`: the identities hold at the centre `(0, 0)` for every
  `K_i`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Fill

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (G : GlueDataN A) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SE" => secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "TT" => glueFam jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "SB" => S2Q.qSecSc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono
local notation "FS" => S2Q.qFibSc jStd contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono
local notation "QF" => S2Q.qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
  (p1ncbGlue hA hs0) δ h0 hmono
local notation "QR" => S2Q.qRegRad jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
local notation "RS" => p1ncbRS hA δ h0 hmono hD hs0
local notation "R2" => p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0
local notation "Q1" => p1nctQ1 hA δ h0 hmono hG hδ hδ0 hs0
local notation "Q2" => p1ncrQ2 hA δ h0 hmono G hG hδ hδ0 hs0
local notation "FILL" => p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0

/-! ## 1. The domain -/

/-- **The radius of the domain**: `min (p1ncbRad, qRegRad / (‖R₁‖ + 1))`. -/
def p1nctRad : ℝ :=
  min (p1ncbRad hA δ h0 hmono hD hs0) (QR / (‖RS 0‖ + 1))

lemma p1nctRad_pos : 0 < p1nctRad hA δ h0 hmono hD hs0 :=
  lt_min (p1ncbRad_pos hA δ h0 hmono hD hs0)
    (div_pos (S2Q.qRegRad_pos jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0))
      (by positivity))

set_option quotPrecheck false in
local notation "WT" => {x : EU 0 | ‖x‖ < p1nctRad hA δ h0 hmono hD hs0}

/-- `R₁` maps the ball of radius `p1nctRad` into the ball of radius `qRegRad`. -/
lemma p1nct_RS_mem {x : EU 0} (hx : ‖x‖ < p1nctRad hA δ h0 hmono hD hs0) :
    RS 0 x ∈ ball (0 : (SB) 0) QR := by
  rw [mem_ball, dist_zero_right]
  have hx' : ‖x‖ < QR / (‖RS 0‖ + 1) := hx.trans_le (min_le_right _ _)
  have h1 := (RS 0).le_opNorm x
  have h2 : 0 < ‖RS 0‖ + 1 := by positivity
  rw [lt_div_iff₀ h2] at hx'
  nlinarith [norm_nonneg x, norm_nonneg (RS 0)]

lemma p1nct_sub_ball : WT ⊆ {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0} :=
  fun x (hx : ‖x‖ < p1nctRad hA δ h0 hmono hD hs0) =>
    (show ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0 from hx.trans_le (min_le_left _ _))

/-- The filled section in the form `S_a x + N(x) + c(a)` is sc-smooth on the domain. -/
theorem p1nct_isScSmooth {e : SE 0} (he : e ∈ (SE).smooth) :
    IsScSmooth (p1ncpDom EU (glA0 hG) WT)
      (p1ncpMap (p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) (p1ncpC hA δ h0 hmono G hG hδ hδ0 e)) :=
  (p1ncp_isScSmooth hA δ h0 hmono hD G hG hδ hδ0 hs0 he).of_subset
    (isScDomain_p1ncgDom hA δ h0 hmono hD hG (p1ncs_isOpen_ball hA δ h0 hmono hD _))
    fun _ hp => And.intro hp.1 (p1nct_sub_ball hA δ h0 hmono hD hs0 hp.2)

/-! ## 2. The hypotheses -/

/-- **Proposition 4.23 (1) for the first model**: the linearization of `qF` at every smooth
point of the ball of radius `qRegRad` is sc-Fredholm. -/
def P1NCTQFred : Prop :=
  ∀ (x : (SB) 1) (hx : x ∈ (SB).lvlSet (ball 0 QR) 1) (hs : x ∈ (SB).smoothLvl 1),
    IsScFredholm (derivOpAt ((p1nct_lacLvl_qF hA δ h0 hmono hs0).isScSmooth isOpen_ball) hx hs)

/-- **The identity for the first model**: `qF(R₁ x) = Q₁ f̃(a, x) + K₁ x` on the domain, for an
sc⁺-operator `K₁`. -/
def P1NCTI1 (e : SE 0) : Prop :=
  ∃ K₁ : ScPlus EU FS, ∀ p ∈ p1ncpDom EU (glA0 hG) WT,
    QF (RS 0 p.2) = Q1 0 (FILL e p) + K₁.toScOperator 0 p.2

/-- **The identity for the second model**: `T_a(e + R₂ x) = Q₂ f̃(a, x) + K₂ x + T₀ e` on the
domain, for an sc⁺-operator `K₂`. -/
def P1NCTI2 (e : SE 0) : Prop :=
  ∃ K₂ : ScPlus EU SF, ∀ p ∈ p1ncpDom EU (glA0 hG) WT,
    TT p.1 0 (e + R2 0 p.2) = Q2 0 (FILL e p) + K₂.toScOperator 0 p.2 + DD 0 e

/-! ## 3. The data -/

/-- The inclusion of `E_{u₀}` in the blocks is a closed embedding on every level. -/
lemma p1nct_iota_isClosedEmbedding (m : ℕ) :
    Topology.IsClosedEmbedding (p1ncrIota hA δ h0 hmono hD m) := by
  have hc : IsClosed (((blocks A δ h0 hmono).levelSub (p1NEu hA δ h0 hmono) m :
      Submodule ℝ ((blocks A δ h0 hmono) m)) : Set ((blocks A δ h0 hmono) m)) :=
    (p1n_isScSubspace_Eu hA δ h0 hmono hD).isClosed.preimage
      ((blocks A δ h0 hmono).toBase m).continuous
  exact hc.isClosedEmbedding_subtypeVal

variable {hA δ h0 hmono hD G hG hδ hδ0 hs0} in
/-- **The patching data of the filled section**, under `P1NCTQFred`, `P1NCTI1 e`,
`P1NCTI2 e`. -/
def p1nctData {e : SE 0} (he : e ∈ (SE).smooth) (hQ : P1NCTQFred hA δ h0 hmono hs0)
    (h1 : P1NCTI1 hA δ h0 hmono hD G hG hδ hδ0 hs0 e)
    (h2 : P1NCTI2 hA δ h0 hmono hD G hG hδ hδ0 hs0 e) :
    P1NCTData EU FU (blocks A δ h0 hmono) SB FS SE SF where
  S := p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0
  N := p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0
  c := p1ncpC hA δ h0 hmono G hG hδ hδ0 e
  r := glA0 hG
  W := WT
  f₁ := QF
  U₁ := ball 0 QR
  T := TT
  ι := p1ncrIota hA δ h0 hmono hD
  R₁ := RS
  R₂ := R2
  S₁ := p1ncrS1 hA δ h0 hmono hs0
  S₂ := p1ncrS2 hA δ h0 hmono G hG hδ hδ0 hs0
  Q₁ := Q1
  Q₂ := Q2
  K₁ := h1.choose
  K₂ := h2.choose
  e₂ := e
  c₁ := 0
  c₂ := DD 0 e
  hr := glA0_pos hG
  hW := p1ncs_isOpen_ball hA δ h0 hmono hD _
  hW0 := by
    change ‖(0 : EU 0)‖ < _
    rw [norm_zero]; exact p1nctRad_pos hA δ h0 hmono hD hs0
  hN := p1ncp_lacLvl_N hA δ h0 hmono hD hG hδ hδ0 hs0
  hc := p1ncpC_smooth hA δ h0 hmono G hG hδ hδ0 he
  hf := p1nct_isScSmooth hA δ h0 hmono hD G hG hδ hδ0 hs0 he
  hf₁ := p1nct_lacLvl_qF hA δ h0 hmono hs0
  hU₁ := isOpen_ball
  h47₁ := p1nct_prop_4_7_qF hA δ h0 hmono hs0
  h423₁ := hQ
  hT := fun a _ => (p1ncp_model_family hA δ h0 hmono G hG hδ hδ0).1 a
  hTs := (p1ncp_model_family hA δ h0 hmono G hG hδ hδ0).2.1
  hTc := (p1ncp_model_family hA δ h0 hmono G hG hδ hδ0).2.2
  he₂ := he
  hc₁ := (FS).smooth.zero_mem
  hc₂ := (DD).map_smooth he
  hι := p1ncrIota_reflect hA δ h0 hmono hD
  hιe := p1nct_iota_isClosedEmbedding hA δ h0 hmono hD
  hS := p1ncr_partition hA δ h0 hmono hD G hG hδ hδ0 hs0
  hW₁ := fun _ hx => p1nct_RS_mem hA δ h0 hmono hD hs0 hx
  hI₁ := fun p hp => by
    rw [add_zero, ← p1ncbFill_eq]
    exact h1.choose_spec p hp
  hI₂ := fun p hp => by
    rw [← p1ncbFill_eq]
    exact h2.choose_spec p hp

/-- **Propositions 4.7, 4.23 and 4.25 for the filled section of the chart**: for a smooth point
`e`, under `P1NCTQFred`, `P1NCTI1 e`, `P1NCTI2 e`, and when the operators `S_a + D N(x)` on level
`0` are Fredholm of index `d` at the smooth points of the domain, the filled section satisfies
`P1NCFCore` on `{|a| < a₀} × {‖x‖ < p1nctRad}` with the index `d + 2`: it is sc-smooth,
Propositions 4.7, 4.23 and 4.25 hold, and the linearization at `(0, 0)` has index `d + 2`. -/
theorem p1nct_core {e : SE 0} (he : e ∈ (SE).smooth) (hQ : P1NCTQFred hA δ h0 hmono hs0)
    (h1 : P1NCTI1 hA δ h0 hmono hD G hG hδ hδ0 hs0 e)
    (h2 : P1NCTI2 hA δ h0 hmono hD G hG hδ hδ0 hs0 e) {d : ℤ}
    (HF : ∀ a : ℂ, ‖a‖ < glA0 hG → ∀ x : EU 0, ‖x‖ < p1nctRad hA δ h0 hmono hD hs0 →
      x ∈ (EU).smooth →
      (p1ncpOp (p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) 0 a x).IsFredholm ∧
      fredholmIndex (p1ncpOp (p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) 0 a x) = d) :
    P1NCFCore (p1ncgDom hA δ h0 hmono hD hG WT) (FILL e) (d + 2) := by
  have h := (p1nctData he hQ h1 h2).core (d := d) fun a ha x hx hxs => HF a ha x hx hxs
  have hf : (p1nctData he hQ h1 h2).f = FILL e :=
    (p1ncbFill_eq hA δ h0 hmono hD G hG hδ hδ0 hs0 e).symm
  rw [hf] at h
  exact h

/-! ## 4. The identities from `a = 0` and the part of the gluing parameter -/

/-- `f̃(a, x) = f̃(0, x) + Θ⁺ (T_a − T₀)(e + Θ⁻ x)`. -/
lemma p1nct_fill_split (e : SE 0) (p : (linFamDom EU) 0) :
    FILL e p = FILL e ((0 : ℂ), p.2) + p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e p := by
  change p1ncgFillOf hA δ h0 hmono hD G hG hδ hδ0 _ e p =
    p1ncgFillOf hA δ h0 hmono hD G hG hδ hδ0 _ e ((0 : ℂ), p.2) +
      p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e p
  unfold p1ncgFillOf
  rw [p1ncgGlue_zero, add_zero]

/-- **`Q₁` kills the part of the gluing parameter** on the domain. -/
def P1NCTGlue1 (e : SE 0) : Prop :=
  ∀ p ∈ p1ncpDom EU (glA0 hG) WT, Q1 0 (p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e p) = 0

/-- **`Q₂` recovers the part of the gluing parameter**:
`Q₂ Θ⁺ (T_a − T₀)(e + Θ⁻ x) = (T_a − T₀)(e + R₂ x)` on the domain. -/
def P1NCTGlue2 (e : SE 0) : Prop :=
  ∀ p ∈ p1ncpDom EU (glA0 hG) WT, Q2 0 (p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e p) =
    TT p.1 0 (e + R2 0 p.2) - DD 0 (e + R2 0 p.2)

/-- **The first identity from `a = 0`**: if `qF(R₁ x) = Q₁ f̃(0, x) + K₁ x` on the ball and
`P1NCTGlue1 e`, then `P1NCTI1 e`. -/
theorem p1nct_I1_of {e : SE 0} (h0' : ∃ K₁ : ScPlus EU FS, ∀ x ∈ WT,
      QF (RS 0 x) = Q1 0 (FILL e ((0 : ℂ), x)) + K₁.toScOperator 0 x)
    (hg : P1NCTGlue1 hA δ h0 hmono hD G hG hδ hδ0 hs0 e) :
    P1NCTI1 hA δ h0 hmono hD G hG hδ hδ0 hs0 e := by
  obtain ⟨K₁, hK⟩ := h0'
  refine ⟨K₁, fun p hp => ?_⟩
  rw [p1nct_fill_split, map_add, hg p hp, add_zero]
  exact hK p.2 hp.2

/-- **The second identity from `a = 0`**: if `T₀(R₂ x) = Q₂ f̃(0, x) + K₂ x` on the ball and
`P1NCTGlue2 e`, then `P1NCTI2 e`. -/
theorem p1nct_I2_of {e : SE 0} (h0' : ∃ K₂ : ScPlus EU SF, ∀ x ∈ WT,
      DD 0 (R2 0 x) = Q2 0 (FILL e ((0 : ℂ), x)) + K₂.toScOperator 0 x)
    (hg : P1NCTGlue2 hA δ h0 hmono hD G hG hδ hδ0 hs0 e) :
    P1NCTI2 hA δ h0 hmono hD G hG hδ hδ0 hs0 e := by
  obtain ⟨K₂, hK⟩ := h0'
  refine ⟨K₂, fun p hp => ?_⟩
  rw [p1nct_fill_split, map_add (Q2 0), hg p hp, map_add (DD 0),
    eq_sub_of_add_eq (hK p.2 hp.2).symm, map_add (TT p.1 0)]
  abel

/-! ## 5. The statements on `a = 0` and at the centre -/

/-- `P1NCTGlue1` holds on `a = 0`. -/
lemma p1nct_glue1_zero (e : SE 0) (x : EU 0) :
    Q1 0 (p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e ((0 : ℂ), x)) = 0 := by
  rw [p1ncgGlue_zero, map_zero]

/-- `P1NCTGlue2` holds on `a = 0`. -/
lemma p1nct_glue2_zero (e : SE 0) (x : EU 0) :
    Q2 0 (p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e ((0 : ℂ), x)) =
      TT 0 0 (e + R2 0 x) - DD 0 (e + R2 0 x) := by
  rw [p1ncgGlue_zero, map_zero]
  have h := fGlue_zero jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG (e + R2 0 x)
  change (0 : SF 0) = TT ((0 : ℂ), e + R2 0 x).1 0 ((0 : ℂ), e + R2 0 x).2 - _
  change (0 : SF 0) = fGlue jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
    ((0 : ℂ), e + R2 0 x) - _
  rw [h, sub_self]

/-- The filled section vanishes at the centre. -/
lemma p1nct_fill_centre (e : SE 0) : FILL e 0 = 0 := by
  have hq : QF 0 = 0 :=
    S2Q.qF_zero jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0)
      δ h0 hmono dbar_ncMU
  rw [p1ncbFill_eq]
  change p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0 0 0 0 +
      p1ncsPart hA δ h0 hmono hG hδ hδ0 hs0 0 (p1ncbRF hA δ h0 hmono hs0 0 (QF (RS 0 0))) +
      p1ncpC hA δ h0 hmono G hG hδ hδ0 e 0 = 0
  rw [map_zero, map_zero, hq, map_zero, map_zero, zero_add, zero_add, p1ncpC]
  have h := fGlue_zero jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG e
  change p1ncgUpF hA δ h0 hmono G hG hδ hδ0 0
    (fGlue jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ((0 : ℂ), e) - DD 0 e) = 0
  rw [h, sub_self, map_zero]

/-- **The first identity holds at the centre**, for every `K₁`. -/
lemma p1nct_I1_centre (e : SE 0) (K₁ : ScPlus EU FS) :
    QF (RS 0 (0 : (linFamDom EU) 0).2) =
      Q1 0 (FILL e 0) + K₁.toScOperator 0 (0 : (linFamDom EU) 0).2 := by
  rw [p1nct_fill_centre, Prod.snd_zero, map_zero, map_zero, map_zero, add_zero]
  exact S2Q.qF_zero jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0)
    δ h0 hmono dbar_ncMU

/-- **The second identity holds at the centre**, for every `K₂`. -/
lemma p1nct_I2_centre (e : SE 0) (K₂ : ScPlus EU SF) :
    TT (0 : (linFamDom EU) 0).1 0 (e + R2 0 (0 : (linFamDom EU) 0).2) =
      Q2 0 (FILL e 0) + K₂.toScOperator 0 (0 : (linFamDom EU) 0).2 + DD 0 e := by
  rw [p1nct_fill_centre, Prod.snd_zero, Prod.fst_zero, map_zero, map_zero, map_zero, add_zero,
    zero_add, zero_add]
  exact fGlue_zero jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG e

end Fill

end GWMemoir
