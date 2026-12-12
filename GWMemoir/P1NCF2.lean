import GWMemoir.P1NCDFlat
import GWMemoir.P1NCOForm
import GWMemoir.P1NCF2Coef

/-!
# The operator along the centre of a ghost-bubble chart is the linearization of the section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (1) (p. 118), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, at
the centre `u₀ = p1NFold` of the chart of a stratum `D_{ij}`, with the local addition `p1NLoc`.

The statement `P1NCDFactor N` of `GWMemoir.P1NCDFill` says that the operator `p1nclD N` along
`u₀` is the linearization `p1ncdD` of the section over `a = 0`, in the fibre blocks.  By
`GWMemoir.p1ncdFactor_iff` and `GWMemoir.p1ncd_hasDerivAt_F0` it is the equality of the
derivative at `t = 0` of the blocks `t ↦ p1ncF0 (t k)` with `p1nclOp k`, for the directions `k`
of level `1`.  The blocks of `p1ncF0 (t k)` are the representatives of `f_{u₀}(t η_k)`, those of
`p1nclOp k` the representatives of the form `p1ncoForm η_k` (`GWMemoir.p1ncoForm_isFormRep`).

* On the ghost sphere and at the points of the necks `f_{u₀}(η) = p1ncoForm η`
  (`p1ncf2_fu_ghost`, `p1ncf2_fu_neck`), so these blocks of `p1ncF0 x` are those of `p1nclOp x`
  (`p1ncf2_ghost_block`, `p1ncf2_neck_block`).
* On a disc of the main sphere, at every point of `r² < 1/8`, the form `f_{u₀}(t η)` read in the
  chart of the disc has the derivative `p1ncoForm η` at `t = 0`
  (**`p1ncf2_hasDerivAt_disc`**, from `GWMemoir.p1ncf2_hasDerivAt_qFu`).
* A derivative in `H^{m,δ}` whose values converge pointwise almost everywhere has the pointwise
  limit as its values (**`p1ncf2_val_deriv`**), which gives the blocks on the discs of the main
  sphere (`p1ncf2_main_block`).

## Main results

* **`p1ncf2_factor`**: `P1NCDFactor N` for every `N : P1NCLData A`;
* **`p1ncf2_derivOpAt`**, **`p1ncf2_ker_iff`**, **`p1ncf2_kerHol`**: the linearization of the
  filled section at the centre is `p1nclOp` on `E_{u₀}` in the fibre blocks, its kernel is the
  space of the `(a, v)` with `η_v` a holomorphic field along `u₀`, and `P1NCKerHol` holds, for
  every smooth point `e`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Derivatives in `H^{m,δ}` and pointwise limits -/

/-- **The values of a derivative in `H^{m,δ}` are the pointwise derivatives**: if `t ↦ f t` has
the derivative `D` at `0` in `H^{m,δ}`, the values of `f t` are `g t` almost everywhere for `t`
near `0`, and `t ↦ g t p` has the derivative `G p` at `0` for almost every `p`, then the values
of `D` are `G` almost everywhere. -/
theorem p1ncf2_val_deriv {m : ℕ} {d : ℝ} {hd : 0 ≤ d} {f : ℝ → H m hd} {D : H m hd}
    (hf : HasDerivAt f D 0) {g : ℝ → ℝ × ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), (H.val (f t) : ℝ × ℝ → ℝ) =ᵐ[cyl] g t)
    (hG : ∀ᵐ p ∂cyl, HasDerivAt (fun t => g t p) (G p) 0) :
    (H.val D : ℝ × ℝ → ℝ) =ᵐ[cyl] G := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hg
  set tn : ℕ → ℝ := fun n => ε / ((n : ℝ) + 2) with htn_def
  have htpos : ∀ n, 0 < tn n := fun n => by positivity
  have htlt : ∀ n, dist (tn n) 0 < ε := fun n => by
    rw [Real.dist_eq, sub_zero, abs_of_pos (htpos n)]
    exact div_lt_self hε (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have htn0 : Tendsto tn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have htn : Tendsto tn atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htn0, Eventually.of_forall fun n => (htpos n).ne'⟩
  have hs : Tendsto (fun t : ℝ => t⁻¹ • (f (0 + t) - f 0)) (𝓝[≠] 0) (𝓝 D) :=
    hasDerivAt_iff_tendsto_slope_zero.1 hf
  have h1 : Tendsto (fun n => valCLM m hd ((tn n)⁻¹ • (f (0 + tn n) - f 0))) atTop
      (𝓝 (valCLM m hd D)) := ((valCLM m hd).continuous.tendsto D).comp (hs.comp htn)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h0 : (H.val (f 0) : ℝ × ℝ → ℝ) =ᵐ[cyl] g 0 := hball (by rw [dist_self]; exact hε)
  have hn : ∀ n, ∀ᵐ p ∂cyl, (valCLM m hd ((tn n)⁻¹ • (f (0 + tn n) - f 0)) : ℝ × ℝ → ℝ) p =
      (tn n)⁻¹ • (g (0 + tn n) p - g 0 p) := fun n => by
    have e : valCLM m hd ((tn n)⁻¹ • (f (0 + tn n) - f 0)) =
        (tn n)⁻¹ • (valCLM m hd (f (tn n)) - valCLM m hd (f 0)) := by
      rw [zero_add, map_smul, map_sub]
    have e3 : (valCLM m hd (f (tn n)) : ℝ × ℝ → ℝ) =ᵐ[cyl] g (tn n) := hball (htlt n)
    have e4 : (valCLM m hd (f 0) : ℝ × ℝ → ℝ) =ᵐ[cyl] g 0 := h0
    rw [e]
    filter_upwards [Lp.coeFn_smul (tn n)⁻¹ (valCLM m hd (f (tn n)) - valCLM m hd (f 0)),
      Lp.coeFn_sub (valCLM m hd (f (tn n))) (valCLM m hd (f 0)), e3, e4] with p e1 e2 e3 e4
    rw [e1, Pi.smul_apply, e2, Pi.sub_apply, e3, e4, zero_add]
  filter_upwards [hae, ae_all_iff.2 hn, hG] with p hp1 hp2 hp3
  have hsl : Tendsto (fun t : ℝ => t⁻¹ • (g (0 + t) p - g 0 p)) (𝓝[≠] 0) (𝓝 (G p)) :=
    hasDerivAt_iff_tendsto_slope_zero.1 hp3
  have h2 : Tendsto (fun i => (valCLM m hd ((tn (ns i))⁻¹ • (f (0 + tn (ns i)) - f 0)) :
      ℝ × ℝ → ℝ) p) atTop (𝓝 (G p)) :=
    (hsl.comp (htn.comp hns.tendsto_atTop)).congr fun i => (hp2 (ns i)).symm
  exact tendsto_nhds_unique hp1 h2

/-! ## 2. The section and the form of the operator at the points near the node -/

lemma p1ncf2_formAt_congr {ξ ξ' : Form E2 twoSpheres} (z y : twoSpheres.S) (h : ξ y = ξ' y) :
    formAt p1NFold z ξ y = formAt p1NFold z ξ' y := by
  unfold formAt
  rw [h]

section Pt

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A)

include N in
/-- **On the ghost sphere `f_{u₀}(η)` is the form of the operator.** -/
theorem p1ncf2_fu_ghost (η : Section E2 twoSpheres) (y : S2) :
    p1ncFu p1NLoc η (Sum.inr y) = p1ncoForm η (Sum.inr y) := by
  have hχ : ∀ᶠ y' in 𝓝 (Sum.inr y : S22), N.χ y' = 1 := by
    have ho : IsOpen (range (Sum.inr : S2 → S22)) := isOpen_range_inr
    filter_upwards [ho.mem_nhds ⟨y, rfl⟩] with x hx
    obtain ⟨y', rfl⟩ := hx
    exact N.ghost y'
  rw [p1ncoForm_up_inr N η y, p1ncs_J0]
  exact (p1ncsLinForm_inr N.χ η y hχ).symm

include N hA in
/-- **At the points of the necks `f_{u₀}(η)` is the form of the operator.** -/
theorem p1ncf2_fu_neck (hs0 : ∀ j, 1 ≤ A.s0 j) (η : Section E2 twoSpheres) (j : Fin A.nn)
    {p : ℝ × ℝ} (hp : A.s0 j < p.1) :
    p1ncFu p1NLoc η (twoSpheres.polar (A.hol j) p) =
      p1ncoForm η (twoSpheres.polar (A.hol j) p) := by
  have hχ := p1nck_chi_one N j hp
  have h2 : p1ncsChi2 (twoSpheres.polar (A.hol j) p) = 1 :=
    (p1ncsChi2_cut hA hs0).neck j p hp.le
  rw [p1ncoForm_neck N hA η j hp, p1ncs_J0]
  revert hχ h2
  generalize twoSpheres.polar (A.hol j) p = y
  intro hχ h2
  rcases y with x | y
  · obtain ⟨hx, h1⟩ := p1ncsChi2_disc x (by rw [h2]; exact one_ne_zero)
    exact (p1ncsLinForm_inl N.χ η hx h1 hχ).symm
  · exact (p1ncsLinForm_inr N.χ η y hχ).symm

end Pt

/-! ## 3. The derivative of the section on the discs of the main sphere -/

section Disc

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma p1ncf2_qC_eq (z : S2) (ξ : Section E2 sphere3) : S2Q.qC ncMU z ξ = s2C z ξ := by
  funext x
  unfold S2Q.qC s2C
  rfl

lemma p1ncf2_main_smul (t : ℝ) (η : Section E2 twoSpheres) :
    p1ncMain (t • η) = t • p1ncMain η := rfl

/-- On the main sphere the section read in the chart `ψ_z` is the section of the identity of
`S²` read in that chart. -/
lemma p1ncf2_formAt_inl (η : Section E2 twoSpheres) (z y : S2) :
    formAt p1NFold (Sum.inl z : twoSpheres.S) (p1ncFu p1NLoc η) (Sum.inl y) =
      formAt ncMU z (S2Q.qFu jStd p1NLoc ncMU (p1ncMain η)) y := by
  have e := p1ncs_fu_inl η (η' := p1ncMain η) (y := y) (Eventually.of_forall fun _ => rfl)
  have e1 : tangentCoordChange 𝓘(ℝ, E2) (Sum.inl z : S22) (Sum.inl y) (Sum.inl y) =
      tangentCoordChange 𝓘(ℝ, E2) z y y :=
    tangentCoordChange_inl (I := 𝓘(ℝ, E2)) (M' := S2) z y y
  change (tangentCoordChange 𝓘(ℝ, E2) y z y).comp ((p1ncFu p1NLoc η (Sum.inl y)).comp
      (tangentCoordChange 𝓘(ℝ, E2) (Sum.inl z : S22) (Sum.inl y) (Sum.inl y))) =
    (tangentCoordChange 𝓘(ℝ, E2) y z y).comp ((S2Q.qFu jStd p1NLoc ncMU (p1ncMain η) y).comp
      (tangentCoordChange 𝓘(ℝ, E2) z y y))
  rw [e, e1]

include hA in
/-- **The derivative at `t = 0` of `t ↦ f_{u₀}(t η)` on a disc of the main sphere**: at every
point of `r² < 1/8`, read in the chart of the disc, it is the form `p1ncoForm η` of the
operator. -/
theorem p1ncf2_hasDerivAt_disc {η : Section E2 twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v) (i : Fin A.nd)
    {z : S2} (hci : A.center i = Sum.inl z) {p : ℝ × ℝ} (hp : p ∈ discD) :
    HasDerivAt (fun t : ℝ => formAt p1NFold (A.center i) (p1ncFu p1NLoc (t • η))
        (twoSpheres.discPt (A.center i) (A.ε i) p))
      (formAt p1NFold (A.center i) (p1ncoForm η) (twoSpheres.discPt (A.center i) (A.ε i) p))
      0 := by
  have hdiff := (p1nckC_hasFDerivAt hA i η
    fun k => p1nck_differentiableAt_cU hA δ h0 hmono hc hr i k hp).1
  rw [hci, p1nckC_inl, p1nck_place_inl, ← p1ncf2_qC_eq] at hdiff
  have hys : sphere3.discPt z (A.ε i) p ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
    discPt_mem_source sphere3_chartsOnto z _ p
  have hpl : extChartAt 𝓘(ℝ, E2) z (sphere3.discPt z (A.ε i) p) = sphere3.place z (A.ε i) p :=
    extChartAt_discPt sphere3_chartsOnto z _ p
  have hy : (extChartAt 𝓘(ℝ, E2) z).symm (sphere3.place z (A.ε i) p) =
      sphere3.discPt z (A.ε i) p := by
    rw [← hpl]; exact (extChartAt 𝓘(ℝ, E2) z).left_inv hys
  have key := p1ncf2_hasDerivAt_qFu p1NLoc z (p1ncMain η) hdiff
  rw [hy, p1ncf2_qC_eq] at key
  have eD : formAt p1NFold (A.center i) (p1ncoForm η)
      (twoSpheres.discPt (A.center i) (A.ε i) p) =
      (1 / 2 : ℝ) • p1ncoTwS (p1ncMain η) z (sphere3.discPt z (A.ε i) p) :=
    (by rw [hci, discPt_inl_two]; rfl : _ = formAt p1NFold (Sum.inl z : twoSpheres.S)
      (p1ncoForm η) (Sum.inl (sphere3.discPt z (A.ε i) p))).trans (p1ncoForm_formAt_inl η hys)
  have eF : ∀ t : ℝ, formAt ncMU z (S2Q.qFu jStd p1NLoc ncMU (t • p1ncMain η))
      (sphere3.discPt z (A.ε i) p) =
      formAt p1NFold (A.center i) (p1ncFu p1NLoc (t • η))
        (twoSpheres.discPt (A.center i) (A.ε i) p) := fun t =>
    ((by rw [hci, discPt_inl_two]; rfl : formAt p1NFold (A.center i) (p1ncFu p1NLoc (t • η))
        (twoSpheres.discPt (A.center i) (A.ε i) p) = formAt p1NFold (Sum.inl z : twoSpheres.S)
      (p1ncFu p1NLoc (t • η)) (Sum.inl (sphere3.discPt z (A.ε i) p))).trans
      ((p1ncf2_formAt_inl (t • η) z _).trans (by rw [p1ncf2_main_smul]))).symm
  rw [eD]
  unfold p1ncoTwS
  rw [hpl]
  exact key.congr_of_eventuallyEq (Eventually.of_forall fun t => (eF t).symm)

end Disc

/-! ## 4. The blocks -/

section Blocks

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (G : GlueDataN A) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SE" => secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono

include hs0 in
/-- **The neck blocks of the section over `a = 0` are those of `p1nclOp`.** -/
theorem p1ncf2_neck_block {x : EU 0} (hx : P1NCHasRep hA δ h0 hmono hD x) (j : Fin A.nn)
    (k : Fin (Module.finrank ℝ E2)) :
    (p1ncF0 hA δ h0 hmono hD x).2 (j, k) = (p1nclOp N hA δ h0 hmono 0 x.1).2 (j, k) := by
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  set η := p1NEta hA δ h0 hmono hD x with hη
  have h1 := (p1ncF0_rep hA δ h0 hmono hD hx).2 j k
  have h2 := (p1ncoForm_isFormRep N hA δ h0 hmono hc hr).2 j k
  refine H_ext_ae (h1.trans (EventuallyEq.trans (Eventually.of_forall fun p => ?_) h2.symm))
  by_cases hp : A.s0 j < p.1
  · change Real.smoothTransition (p.1 - A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (p1NFold (twoSpheres.polar (A.hol j) p)) (p1NFold (A.node j))
        (p1NFold (twoSpheres.polar (A.hol j) p))
        (p1ncFu p1NLoc η (twoSpheres.polar (A.hol j) p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) p (1, 0)))) =
      Real.smoothTransition (p.1 - A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (p1NFold (twoSpheres.polar (A.hol j) p)) (p1NFold (A.node j))
        (p1NFold (twoSpheres.polar (A.hol j) p))
        (p1ncoForm η (twoSpheres.polar (A.hol j) p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) p (1, 0))))
    rw [p1ncf2_fu_neck N hA hs0 η j hp]
  · have h0' : Real.smoothTransition (p.1 - A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    change Real.smoothTransition (p.1 - A.s0 j) * _ = Real.smoothTransition (p.1 - A.s0 j) * _
    rw [h0', zero_mul, zero_mul]

/-- **The blocks of the section over `a = 0` on a disc of the ghost sphere are those of
`p1nclOp`.** -/
theorem p1ncf2_ghost_block {x : EU 0} (hx : P1NCHasRep hA δ h0 hmono hD x) (i : Fin A.nd)
    {z : S2} (hci : A.center i = Sum.inr z) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    (p1ncF0 hA δ h0 hmono hD x).1 (i, d, k) = (p1nclOp N hA δ h0 hmono 0 x.1).1 (i, d, k) := by
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  set η := p1NEta hA δ h0 hmono hD x with hη
  have h1 := (p1ncF0_rep hA δ h0 hmono hD hx).1 i d k
  have h2 := (p1ncoForm_isFormRep N hA δ h0 hmono hc hr).1 i d k
  refine H_ext_ae (h1.trans (EventuallyEq.trans (Eventually.of_forall fun p => ?_) h2.symm))
  have e : p1ncFu p1NLoc η (twoSpheres.discPt (A.center i) (A.ε i) p) =
      p1ncoForm η (twoSpheres.discPt (A.center i) (A.ε i) p) := by
    rw [hci, discPt_inr_two]
    exact p1ncf2_fu_ghost N η _
  change discCut p * crd k (formAt p1NFold (A.center i) (p1ncFu p1NLoc η)
      (twoSpheres.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single d 1)) =
    discCut p * crd k (formAt p1NFold (A.center i) (p1ncoForm η)
      (twoSpheres.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single d 1))
  rw [p1ncf2_formAt_congr _ _ e]

/-- `‖t x‖ < p1ncbRad` for `t` near `0`. -/
lemma p1ncf2_eventually_ball (x : EU 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖t • x‖ < p1ncbRad hA δ h0 hmono hD hs0 := by
  have hc : Continuous fun t : ℝ => ‖t • x‖ := by fun_prop
  refine hc.continuousAt.eventually_lt continuousAt_const ?_
  simp only [zero_smul, norm_zero]
  exact p1ncbRad_pos hA δ h0 hmono hD hs0

include G hG hδ hδ0 hs0 in
/-- **A block of the derivative on which the section is `p1nclOp`**: if a continuous linear map
`π` on the fibre blocks takes the same value on `p1ncF0 y` and on `p1nclOp y` whenever
`f_{u₀}(η_y)` has representatives, then it takes the same value on the derivative at `t = 0` of
`t ↦ p1ncF0 (t x)` and on `p1nclOp x`. -/
theorem p1ncf2_lin_block {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (π : (FB) 0 →L[ℝ] Y) {x : EU 0} {D' : (FB) 0}
    (hd : HasDerivAt (fun t : ℝ => p1ncF0 hA δ h0 hmono hD (t • x)) D' 0)
    (hπ : ∀ y : EU 0, P1NCHasRep hA δ h0 hmono hD y →
      π (p1ncF0 hA δ h0 hmono hD y) = π (p1nclOp N hA δ h0 hmono 0 y.1)) :
    π D' = π (p1nclOp N hA δ h0 hmono 0 x.1) := by
  have hf := π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hev : (fun t : ℝ => t • π (p1nclOp N hA δ h0 hmono 0 x.1)) =ᶠ[𝓝 0]
      (π ∘ fun t : ℝ => p1ncF0 hA δ h0 hmono hD (t • x)) := by
    filter_upwards [p1ncf2_eventually_ball hA δ h0 hmono hD hs0 x] with t ht
    have h := hπ (t • x) (p1ncb_hasRep hA δ h0 hmono hD G hG hδ hδ0 hs0 _ ht)
    have e : (t • x).1 = t • x.1 := rfl
    rw [Function.comp_apply, h, e, map_smul]
    exact (π.map_smul t _).symm
  have hl : HasDerivAt (fun t : ℝ => t • π (p1nclOp N hA δ h0 hmono 0 x.1))
      (π (p1nclOp N hA δ h0 hmono 0 x.1)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (π (p1nclOp N hA δ h0 hmono 0 x.1))
  exact (hf.congr_of_eventuallyEq hev).unique hl

include G hG hδ hδ0 hs0 in
/-- **The blocks of the derivative on a disc of the main sphere are those of `p1nclOp`.** -/
theorem p1ncf2_main_block {x : EU 0} {D' : (FB) 0}
    (hd : HasDerivAt (fun t : ℝ => p1ncF0 hA δ h0 hmono hD (t • x)) D' 0) (i : Fin A.nd)
    {z : S2} (hci : A.center i = Sum.inl z) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    D'.1 (i, d, k) = (p1nclOp N hA δ h0 hmono 0 x.1).1 (i, d, k) := by
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  set η := p1NEta hA δ h0 hmono hD x with hη
  have hηt : ∀ t : ℝ, p1NEta hA δ h0 hmono hD (t • x) = t • η := fun t =>
    p1NEta_eq hA δ h0 hmono hD (x := t • x) (hc.smul t) (hr.smul t)
  set π : (FB) 0 →L[ℝ] H 2 (Neck.δ_nonneg δ h0 hmono 0) :=
    (ContinuousLinearMap.proj (i, d, k)).comp (ContinuousLinearMap.fst ℝ _ _) with hπ
  have hf : HasDerivAt (fun t : ℝ => π (p1ncF0 hA δ h0 hmono hD (t • x))) (π D') 0 :=
    π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ), (H.val (π (p1ncF0 hA δ h0 hmono hD (t • x))) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] formDiscRep (p1NAtlas A hA) i d k (p1ncFu p1NLoc (t • η)) := by
    filter_upwards [p1ncf2_eventually_ball hA δ h0 hmono hD hs0 x] with t ht
    have h := (p1ncF0_rep hA δ h0 hmono hD
      (p1ncb_hasRep hA δ h0 hmono hD G hG hδ hδ0 hs0 _ ht)).1 i d k
    rw [hηt t] at h
    exact h
  have hG' : ∀ᵐ p ∂cyl, HasDerivAt
      (fun t : ℝ => formDiscRep (p1NAtlas A hA) i d k (p1ncFu p1NLoc (t • η)) p)
      (formDiscRep (p1NAtlas A hA) i d k (p1ncoForm η) p) 0 := by
    filter_upwards [ae_disc_or_ext] with p hp
    rcases hp.2 with hpD | hpE
    · have h := p1ncf2_hasDerivAt_disc hA δ h0 hmono hc hr i hci hpD
      have h2 := ((discCut p) • ((crdL k).comp (ContinuousLinearMap.apply ℝ E2
        (EuclideanSpace.single d (1 : ℝ))))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
      exact h2
    · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
      have hz : ∀ ξ : Form E2 twoSpheres, formDiscRep (p1NAtlas A hA) i d k ξ p = 0 := fun ξ => by
        simp [formDiscRep, h0']
      simp only [hz]
      exact hasDerivAt_const _ _
  have h1 := p1ncf2_val_deriv hf hg hG'
  have h2 := (p1ncoForm_isFormRep N hA δ h0 hmono hc hr).1 i d k
  exact H_ext_ae (h1.trans h2.symm)

/-! ## 5. The operator along the centre is the linearization of the section -/

/-- **`P1NCDFactor N`**: on `E_{u₀}` the operator `p1nclD N` along `u₀` is the linearization
`p1ncdD` of the section over `a = 0`, in the fibre blocks. -/
theorem p1ncf2_factor : P1NCDFactor hA δ h0 hmono hD G hG hδ hδ0 hs0 N := by
  rw [p1ncdFactor_iff]
  intro k₁
  have hd := p1ncd_hasDerivAt_F0 hA δ h0 hmono hD G hG hδ hδ0 hs0 k₁
  suffices e : (p1ncdD hA δ h0 hmono hD G hG hδ hδ0 hs0 0 ((EU).toBase 1 k₁)).1 =
      p1nclD N hA δ h0 hmono hD 0 ((EU).toBase 1 k₁) by
    rw [← e]; exact hd
  rw [p1nclD_apply]
  refine Prod.ext (funext fun ⟨i, d, k⟩ => ?_) (funext fun ⟨j, k⟩ => ?_)
  · rcases hci : A.center i with z | z
    · exact p1ncf2_main_block N hA δ h0 hmono hD G hG hδ hδ0 hs0 hd i hci d k
    · exact p1ncf2_lin_block N hA δ h0 hmono hD G hG hδ hδ0 hs0
        ((ContinuousLinearMap.proj (i, d, k)).comp (ContinuousLinearMap.fst ℝ _ _)) hd
        fun y hy => p1ncf2_ghost_block N hA δ h0 hmono hD hy i hci d k
  · exact p1ncf2_lin_block N hA δ h0 hmono hD G hG hδ hδ0 hs0
      ((ContinuousLinearMap.proj (j, k)).comp (ContinuousLinearMap.snd ℝ _ _)) hd
      fun y hy => p1ncf2_neck_block N hA δ h0 hmono hD hs0 hy j k

variable {N hA δ h0 hmono hD G hG hδ hδ0 hs0}

/-- **The linearization of the filled section at the centre `(0, 0)` in the fibre blocks**, for
a smooth point `e`: `D f̃(0, 0)(a, v) = p1nclOp v`. -/
theorem p1ncf2_derivOpAt {e : SE 0} (he : e ∈ (SE).smooth)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet
      (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0}) 1)
    (p : (linFamDom EU) 0) :
    (derivOpAt (isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 he) hx0
        (linFamDom EU).zero_mem_smoothLvl_one 0 p).1 = p1nclOp N hA δ h0 hmono 0 p.2.1 := by
  rw [p1ncd_derivOpAt_smooth he hx0 p,
    ← p1ncf2_factor N hA δ h0 hmono hD G hG hδ hδ0 hs0 p.2]
  rfl

/-- **The kernel of the linearization of the filled section at the centre**, for a smooth
point `e`: `D f̃(0, 0)(a, v) = 0` exactly when `η_v` is a holomorphic field along `u₀`. -/
theorem p1ncf2_ker_iff {e : SE 0} (he : e ∈ (SE).smooth)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet
      (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0}) 1)
    (p : (linFamDom EU) 0) :
    derivOpAt (isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 he) hx0
        (linFamDom EU).zero_mem_smoothLvl_one 0 p = 0 ↔
      P1NCHol (p1NEta hA δ h0 hmono hD p.2) := by
  obtain ⟨N'⟩ := p1ncl_nonempty_data hA ⟨G⟩
  exact p1ncd_ker_iff_smooth (p1ncf2_factor N' hA δ h0 hmono hD G hG hδ hδ0 hs0) he hx0 p

/-- **`P1NCKerHol` for the linearization of the filled section at the centre**, for every
smooth point `e`. -/
theorem p1ncf2_kerHol {e : SE 0} (he : e ∈ (SE).smooth)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet
      (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0}) 1) :
    P1NCKerHol hA δ h0 hmono hD
      (derivOpAt (isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 he) hx0
        (linFamDom EU).zero_mem_smoothLvl_one) := by
  obtain ⟨N'⟩ := p1ncl_nonempty_data hA ⟨G⟩
  exact p1ncd_kerHol_smooth (p1ncf2_factor N' hA δ h0 hmono hD G hG hδ hδ0 hs0) he hx0

end Blocks

end GWMemoir
