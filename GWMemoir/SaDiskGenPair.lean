import GWMemoir.SaDiskGenData
import GWMemoir.SaSpliceCore

/-!
# The node pairs of the disks with unequal scalings at the two nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the space `E` and the
total gluing `Φ_a = (⊕_a, ⊖_a)`, pp. 46–51), Theorem 2.57 (p. 58) and the proof of Lemma 3.17
(pp. 72–74).

Shrinking the disks at the node by `h_x ≥ 0` at `x` and by `h_y ≥ 0` at `y` reads the node pair
`(c, r⁺, r⁻)` as `(c, r⁺(· + h_x), r⁻(· - h_y))` (`sdgSh`, an sc-operator of `E`).  For
`h_x ≠ h_y` the anti-gluing is not invariant: the middle circle of the new neck is the circle
`s = R/2 + (h_x - h_y)/2` of the old one.  The node pair `η'` of the transition is the solution
of `⊕_{a''}(η') = ⊕_a(ξ) ∘ φ`, `⊖_{a''}(η') = 0` (Theorem 2.57 for `GWMemoir.Neck.Trans257.
sdg257_data`).

* `sdgUn`: the sc-operator `(c, [u⁺], [u⁻]) ↦ (c, [χ u⁺(· - h_x)], [χ u⁻(· + h_y)])` back to the
  old coordinates, `χ` the cut-off of `GWMemoir.SaSpliceOps` at `0`.
* `sdgNI σ`: the node pair of the reinsertion at the cut `σ` (`nodePairE ∘ saIns`).
* **`sdg_exact`**: for `h_x, h_y ≥ 1` and `σ ≥ max(h_x, h_y) + 1`, if `z = (e, [ũ⁺], [ũ⁻])` has
  `ũ⁺ = -e` on `(0, σ + 1 - h_x)` and `ũ⁻ = -e` on `(-(σ + 1 - h_y), 0)`, then
  `sdgSh (sdgNI σ (sdgUn z)) = z`: reinserting `z` and reading it in the new coordinates gives `z`
  back.
* **`sdg_glue`**, **`sdg_anti`**: the two equations of Theorem 2.57 for the change of disks, as
  identities in `H³(Z_{a''})` and `H³(ℝ × S¹)`: `⊕_{a''}(η') = θ(⊕_a(ξ))` with `θ` the shift
  `s ↦ s + h_x` (`saShZ`), and `⊖_{a''}(η') = 0`.
* **`sdg_condP`**, **`sdg_condN`**: the difference `η' - sdgSh ξ` has constant part `e` and
  remainders `-e` on `(0, R''/2 - 1)` and on `(-(R''/2 - 1), 0)`, for `R(a) = R(a'') + h_x + h_y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck Trans257

/-! ## 1. The operators -/

section Ops

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {hx hy : ℝ} (hx0 : 0 ≤ hx)
  (hy0 : 0 ≤ hy)

/-- **The node pair in the coordinates of the new disks**, `(c, r⁺, r⁻) ↦
(c, r⁺(· + h_x), r⁻(· - h_y))`, as an sc-operator of `E`. -/
def sdgSh : ScOperator (scPair δ h0 hmono) (scPair δ h0 hmono) :=
  tr257_pairOp δ h0 hmono (tr257_TP δ h0 hmono hx 0 hx0) (tr257_TN δ h0 hmono hy 0 hy0)

lemma sdgSh_apply (x : (scPair δ h0 hmono) 0) :
    sdgSh δ h0 hmono hx0 hy0 0 x =
      (x.1, saShP δ h0 hmono hx0 0 x.2.1, saShN δ h0 hmono hy0 0 x.2.2) := by
  obtain ⟨c, p, q⟩ := x
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + 0) (δ_nonneg δ h0 hmono 0), (LP δ h0 hmono 0).mkQ u = p :=
    (LP δ h0 hmono 0).mkQ_surjective p
  obtain ⟨w, rfl⟩ : ∃ u : H (3 + 0) (δ_nonneg δ h0 hmono 0), (LN δ h0 hmono 0).mkQ u = q :=
    (LN δ h0 hmono 0).mkQ_surjective q
  change (c, (LP δ h0 hmono 0).mkQ (shH (-hx) (-0) u), (LN δ h0 hmono 0).mkQ (shH hy (-0) w)) =
    (c, (LP δ h0 hmono 0).mkQ (shH (-hx) 0 u), (LN δ h0 hmono 0).mkQ (shH hy 0 w))
  rw [neg_zero]

/-- `[u⁺] ↦ [χ u⁺(· - h_x)]` on `H(ℝ⁺ × S¹)`, `χ` the cut-off at `0`. -/
def sdgUnP : ScOperator (scHalfPos δ h0 hmono) (scHalfPos δ h0 hmono) where
  lvl m := (qP δ h0 hmono m).comp ((shH hx 0).comp (saLX δ h0 hmono le_rfl m))
  incl_comm m x := by
    obtain ⟨u, rfl⟩ : ∃ u, Neck.qPo 3 δ h0 hmono (m + 1) u = x := Submodule.mkQ_surjective _ x
    change qP δ h0 hmono m ((scCyl δ h0 hmono).incl m
        (shH hx 0 (saLX δ h0 hmono le_rfl (m + 1) (Neck.qPo 3 δ h0 hmono (m + 1) u)))) =
      qP δ h0 hmono m (shH hx 0 (saLX δ h0 hmono le_rfl m
        ((Neck.scHalfPosOff 3 δ h0 hmono).incl m (Neck.qPo 3 δ h0 hmono (m + 1) u))))
    rw [← saLX_incl]
    exact congrArg _ (valCLM_injective rfl)

/-- `[u⁻] ↦ [χ(-·) u⁻(· + h_y)]` on `H(ℝ⁻ × S¹)`. -/
def sdgUnN : ScOperator (scHalfNeg δ h0 hmono) (scHalfNeg δ h0 hmono) where
  lvl m := (qN δ h0 hmono m).comp ((reflH 0 0).comp ((shH hy 0).comp
    (saLY δ h0 hmono le_rfl m)))
  incl_comm m x := by
    obtain ⟨u, rfl⟩ : ∃ u, Neck.qNo 3 δ h0 hmono (m + 1) u = x := Submodule.mkQ_surjective _ x
    change qN δ h0 hmono m ((scCyl δ h0 hmono).incl m (reflH 0 0
        (shH hy 0 (saLY δ h0 hmono le_rfl (m + 1) (Neck.qNo 3 δ h0 hmono (m + 1) u))))) =
      qN δ h0 hmono m (reflH 0 0 (shH hy 0 (saLY δ h0 hmono le_rfl m
        ((Neck.scHalfNegOff 3 δ h0 hmono).incl m (Neck.qNo 3 δ h0 hmono (m + 1) u)))))
    rw [← saLY_incl]
    exact congrArg _ (valCLM_injective rfl)

/-- **Back to the old coordinates**, `(c, [u⁺], [u⁻]) ↦ (c, [χ u⁺(· - h_x)], [χ u⁻(· + h_y)])`. -/
def sdgUn : ScOperator (scPair δ h0 hmono) (scPair δ h0 hmono) :=
  tr257_pairOp δ h0 hmono (sdgUnP δ h0 hmono (hx := hx)) (sdgUnN δ h0 hmono (hy := hy))

/-- **The node pair of the reinsertion** at the cut `σ`: `(c, [χ_σ u⁺ - c (β - χ_σ)],
[(χ_σ u⁻(-·) - c (β - χ_σ))(-·)])`. -/
def sdgNI {σ : ℝ} (hσ : 0 ≤ σ) (x : (scPair δ h0 hmono) 0) : (scPair δ h0 hmono) 0 :=
  (x.1, Neck.qPo 3 δ h0 hmono 0 (saLX δ h0 hmono hσ 0 x.2.1 - x.1 • saEP δ h0 hmono hσ 0),
    Neck.qNo 3 δ h0 hmono 0 (reflH 0 0 (saLY δ h0 hmono hσ 0 x.2.2 - x.1 • saEP δ h0 hmono hσ 0)))

end Ops

/-! ## 2. Reinsertion in the new coordinates -/

section Exact

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The one-sided computation**: for `c ≥ 1`, `σ ≥ c + 1` and `u = -e` on `(0, σ + 1 - c)`,
the function `(χ_σ (χ_0 u)(· - c) - e (β - χ_σ))(· + c)` agrees with `u` on `s > 0`. -/
theorem sdg_exact_core {c σ e : ℝ} (hc : 1 ≤ c) (hσ : c + 1 ≤ σ) (u : H0)
    (hC : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (σ + 1 - c) → (vl u) x = -e) :
    Van (Ioi 0) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (shH (-c) 0 (mulHL _ (mult_reinsCut σ (3 + 0)) (shH c 0 (mulHL _ (mult_reinsCut 0 (3 + 0))
        u)) - e • saEP δ h0 hmono (by linarith : 0 ≤ σ) 0) - u)) := by
  set w : H0 := mulHL _ (mult_reinsCut 0 (3 + 0)) u
  set F : H0 := mulHL _ (mult_reinsCut σ (3 + 0)) (shH c 0 w) -
    e • saEP δ h0 hmono (by linarith : 0 ≤ σ) 0
  have hq := (measurePreserving_shT (-c) 0).quasiMeasurePreserving
  have hvF : (vl F) =ᵐ[cyl] fun y => reinsCut σ y.1 * (vl w) (Neck.shT c 0 y) -
      e * saEPsi σ y.1 := by
    have e1 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))
      (mulHL _ (mult_reinsCut σ (3 + 0)) (shH c 0 w)) (e • saEP δ h0 hmono (by linarith) 0)
    filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (mulHL _ (mult_reinsCut σ (3 + 0)) (shH c 0 w)))
        (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (e • saEP δ h0 hmono (by linarith) 0)),
      val_mulHL _ (mult_reinsCut σ (3 + 0)) (shH c 0 w), val_shH c 0 w,
      Lp.coeFn_smul e (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (saEP δ h0 hmono (by linarith : 0 ≤ σ) 0)),
      val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0)
        (isTest_saEPsi (by linarith : 0 ≤ σ))] with y h1 h2 h3 h4 h5
    have e2 := map_smul (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) e
      (saEP δ h0 hmono (by linarith : 0 ≤ σ) 0)
    change (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) F) y = _
    simp only [F]
    rw [e1, h1, Pi.sub_apply, h2, h3, e2, h4, Pi.smul_apply, smul_eq_mul]
    exact congrArg (fun r => reinsCut σ y.1 * _ - e * r) h5
  have hvF' := hq.ae_eq_comp hvF
  have hw' := hq.ae_eq_comp (Filter.EventuallyEq.refl _ (vl w))
  have e0 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) (shH (-c) 0 F) u
  filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (shH (-c) 0 F))
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u), val_shH (-c) 0 F, hvF',
    val_mulHL _ (mult_reinsCut 0 (3 + 0)) u, hC, ae_snd_mem] with x x1 x2 x3 x4 x5 x6 hx
  clear hw'
  simp only [mem_Ioi] at hx
  erw [e0, x1, Pi.sub_apply, x2]
  simp only [Function.comp] at x3
  rw [x3]
  have hs : Neck.shT c 0 (Neck.shT (-c) 0 x) = x := by
    have := shT_shT' (R := c) (ϑ := 0) x6
    rwa [neg_zero] at this
  rw [hs, x4]
  have hfst : (Neck.shT (-c) 0 x).1 = x.1 + c := by simp [Neck.shT]
  rw [hfst]
  simp only [saEPsi]
  have hβ1 : Real.smoothTransition (x.1 + c) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [hβ1]
  by_cases h1 : σ + 1 ≤ x.1 + c
  · rw [reinsCut_one h1, reinsCut_one (by linarith : (0 : ℝ) + 1 ≤ x.1)]
    ring
  · push Not at h1
    have hu := x5 ⟨hx, by linarith⟩
    rw [hu]
    by_cases h2 : x.1 + c ≤ σ
    · rw [reinsCut_zero h2]; ring
    · push Not at h2
      rw [reinsCut_one (by linarith : (0 : ℝ) + 1 ≤ x.1)]
      ring

/-- The reflection moves the condition on `(-S, 0)` to `(0, S)`. -/
lemma sdg_cond_refl {S e : ℝ} {v : H0}
    (hv : ∀ᵐ x ∂cyl, x.1 ∈ Ioo (-S) 0 → (vl v) x = -e) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 S → (vl (reflH 0 0 v)) x = -e := by
  have h' := (measurePreserving_rfT 0 0).quasiMeasurePreserving.ae hv
  filter_upwards [val_reflH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) 0 0 v, h']
    with x h1 h2 hx
  rw [h1]
  refine h2 ?_
  simp only [rfT, mem_Ioo] at hx ⊢
  constructor <;> linarith [hx.1, hx.2]

variable {hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy)

include hx0 in
/-- **Reinserting and reading in the new coordinates gives the pair back**: for `h_x, h_y ≥ 1`,
`σ ≥ max(h_x, h_y) + 1` and `z = (e, [u], [v])` with `u = -e` on `(0, σ + 1 - h_x)` and
`v = -e` on `(-(σ + 1 - h_y), 0)`, `sdgSh (sdgNI σ (sdgUn z)) = z`. -/
theorem sdg_exact {σ e : ℝ} (hx1 : 1 ≤ hx) (hy1 : 1 ≤ hy) (hσx : hx + 1 ≤ σ) (hσy : hy + 1 ≤ σ)
    (u v : H0) (hu : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (σ + 1 - hx) → (vl u) x = -e)
    (hv : ∀ᵐ x ∂cyl, x.1 ∈ Ioo (-(σ + 1 - hy)) 0 → (vl v) x = -e) :
    sdgSh δ h0 hmono hx0 hy0 0 (sdgNI δ h0 hmono (by linarith : 0 ≤ σ)
      (sdgUn δ h0 hmono (hx := hx) (hy := hy) 0 (e, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v))) =
      (e, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v) := by
  have hσ0 : 0 ≤ σ := by linarith
  rw [sdgSh_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (LP δ h0 hmono 0).mkQ (shH (-hx) 0 (mulHL _ (mult_reinsCut σ (3 + 0))
        (shH hx 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) u)) - e • saEP δ h0 hmono hσ0 0)) =
      (LP δ h0 hmono 0).mkQ u
    exact (Submodule.Quotient.eq _).2 (memL.2 (sdg_exact_core hx1 hσx u hu))
  · have hr := sdg_cond_refl (δ := δ) (h0 := h0) (hmono := hmono) hv
    set W : H0 := mulHL _ (mult_reinsCut σ (3 + 0))
      (shH hy 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) (reflH 0 0 v))) - e • saEP δ h0 hmono hσ0 0
    have e1 : mulHL _ (mult_reinsCut σ (3 + 0)) (reflH 0 0 (reflH 0 0 (shH hy 0
        (mulHL _ (mult_reinsCut 0 (3 + 0)) (reflH 0 0 v))))) - e • saEP δ h0 hmono hσ0 0 = W := by
      rw [reflH_reflH]
    change (LN δ h0 hmono 0).mkQ (shH hy 0 (reflH 0 0 (mulHL _ (mult_reinsCut σ (3 + 0))
        (reflH 0 0 (reflH 0 0 (shH hy 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) (reflH 0 0 v))))) -
          e • saEP δ h0 hmono hσ0 0))) = (LN δ h0 hmono 0).mkQ v
    rw [e1]
    have e2 : (shH hy 0 (reflH 0 0 W) : H0) = reflH 0 0 (shH (-hy) 0 W) := by
      rw [shH_comp_reflH, reflH_comp_shH]
      simp only [zero_add, add_zero, zero_sub, neg_neg, sub_self]
    have e3 : (reflH 0 0 (shH (-hy) 0 W) : H0) - v = reflH 0 0 (shH (-hy) 0 W - reflH 0 0 v) := by
      rw [map_sub (reflH 0 0 : H0 →L[ℝ] H0) (shH (-hy) 0 W) (reflH 0 0 v), reflH_reflH]
    rw [e2]
    refine (Submodule.Quotient.eq _).2 (memL.2 ?_)
    erw [e3]
    exact van_reflH (sdg_exact_core hy1 hσy (reflH 0 0 v) hr) 0 0 fun s hs => by
      simp only [mem_Iio] at hs; simp only [mem_Ioi]; linarith

end Exact

/-! ## 3. The equations of Theorem 2.57 for the change of disks -/

section Solves

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- The translation `z ↦ z + h_x` in the strip coordinates is `shT (-h_x) 0`. -/
lemma sdg_fp (hx : ℝ) : tr257_cylMap (fun z : ℂ => z + (hx : ℂ)) = Neck.shT (-hx) 0 := by
  have e : (fun z : ℂ => z + (hx : ℂ)) = fun z => z + ((hx : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
    funext z; simp
  rw [e, tr257_cylMap_transl, neg_zero]

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy)
  {a b : ℂ} (ha : a ≠ 0) (ha2 : ‖a‖ < 1 / 2) (hb : b ≠ 0) (hb2 : ‖b‖ < 1 / 2)
  (hlen : glLength b = glLength a + hx + hy) (htw : glTwist b = glTwist a)
  {fm : ℝ × ℝ → ℝ × ℝ} {ξ η : (scPair δ h0 hmono) 0}
  (hS : tr257_Solves δ h0 hmono hβ hβ a b (Neck.shT (-hx) 0) fm ξ η)

include ha ha2 hb hb2 hS in
lemma sdg_solves_ne : (∀ U V : H0,
      qZ δ h0 hmono (R := glLength b) 0 U =
        (Phi δ h0 hmono hβ (two_le_glLength hb hb2) (glTwist b) 0 ξ).1 →
      qZ δ h0 hmono (R := glLength a) 0 V =
        (Phi δ h0 hmono hβ (two_le_glLength ha ha2) (glTwist a) 0 η).1 →
      ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (glLength a) → (vl V) x = (vl U) (Neck.shT (-hx) 0 x)) ∧
    (Phi δ h0 hmono hβ (two_le_glLength ha ha2) (glTwist a) 0 η).2 = 0 := by
  unfold tr257_Solves at hS
  rw [dif_neg ha, dif_pos ⟨ha2, hb, hb2⟩] at hS
  exact hS

include ha ha2 hb hb2 hS in
/-- **The anti-gluing equation** `⊖_{a''}(η') = 0`. -/
theorem sdg_anti : (Phi δ h0 hmono hβ (two_le_glLength ha ha2) (glTwist a) 0 η).2 = 0 :=
  (sdg_solves_ne hβ ha ha2 hb hb2 hS).2

include ha ha2 hb hb2 hS in
/-- **The gluing equation** `⊕_{a''}(η') = θ(⊕_a(ξ))`, `θ` the shift `s ↦ s + h_x` from
`H³(Z_a)` to `H³(Z_{a''})`. -/
theorem sdg_glue (hR : glLength a + hx ≤ glLength b) :
    (Phi δ h0 hmono hβ (two_le_glLength ha ha2) (glTwist a) 0 η).1 =
      saShZ δ h0 hmono hx0 0 hR
        (Phi δ h0 hmono hβ (two_le_glLength hb hb2) (glTwist b) 0 ξ).1 := by
  obtain ⟨U, hU⟩ : ∃ U : H0, qZ δ h0 hmono (R := glLength b) 0 U =
      (Phi δ h0 hmono hβ (two_le_glLength hb hb2) (glTwist b) 0 ξ).1 :=
    Submodule.mkQ_surjective _ _
  obtain ⟨V, hV⟩ : ∃ V : H0, qZ δ h0 hmono (R := glLength a) 0 V =
      (Phi δ h0 hmono hβ (two_le_glLength ha ha2) (glTwist a) 0 η).1 :=
    Submodule.mkQ_surjective _ _
  have hE := (sdg_solves_ne hβ ha ha2 hb hb2 hS).1 U V hU hV
  rw [← hU, ← hV]
  change (LZ δ h0 hmono (glLength a) 0).mkQ V = (LZ δ h0 hmono (glLength a) 0).mkQ (shH (-hx) 0 U)
  refine (Submodule.Quotient.eq _).2 (memL.2 ?_)
  have e0 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) V (shH (-hx) 0 U)
  filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) V)
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (shH (-hx) 0 U)), val_shH (-hx) 0 U, hE]
    with x x1 x2 x3 hx'
  erw [e0, x1, Pi.sub_apply, x2, x3 hx', sub_self]

include ha ha2 hb hb2 hS hlen hx0 in
/-- **The `+` remainder of `η' - sdgSh ξ` is `-e` near the new disk at `x`**: with
`ξ = (c, [u], [v])`, `η' = (c'', [u''], [v''])`, `u'' - u(· + h_x) = c - c''` on `(0, S)` for
`S ≤ R(a'')/2 - 1` and `S + h_x ≤ R(a)/2 - 1`. -/
theorem sdg_condP {S c c'' : ℝ} (hS1 : S ≤ glLength a / 2 - 1)
    (hS2 : S + hx ≤ glLength b / 2 - 1) {u v u'' v'' : H0}
    (hξ : ξ = (c, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v))
    (hη : η = (c'', qP δ h0 hmono 0 u'', qN δ h0 hmono 0 v'')) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 S → (vl (u'' - shH (-hx) 0 u)) x = -(c'' - c) := by
  have hU := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ (two_le_glLength hb hb2)
    (glTwist b) c u v
  have hV := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ (two_le_glLength ha ha2)
    (glTwist a) c'' u'' v''
  rw [← hξ] at hU
  rw [← hη] at hV
  have hE := (sdg_solves_ne hβ ha ha2 hb hb2 hS).1 _ _ hU.symm hV.symm
  have hgb := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ (glLength b) (glLength b)
    (glTwist b) c u v
  have hga := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ (glLength a) (glLength a)
    (glTwist a) c'' u'' v''
  have hq := (measurePreserving_shT (-hx) 0).quasiMeasurePreserving
  have hgb' := hq.ae_eq_comp hgb
  have e0 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) u'' (shH (-hx) 0 u)
  filter_upwards [hE, hga, hgb', val_shH (-hx) 0 u, Lp.coeFn_sub (valCLM (3 + 0)
      (Neck.δ_nonneg δ h0 hmono 0) u'') (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (shH (-hx) 0 u))] with x x1 x2 x3 x4 x5 hx'
  simp only [mem_Ioo] at hx'
  have hRa := two_le_glLength ha ha2
  have hRb := two_le_glLength hb hb2
  have hxa : x.1 ∈ Ioo 0 (glLength a) := ⟨hx'.1, by linarith⟩
  have key := x1 hxa
  rw [x2] at key
  simp only [Function.comp] at x3
  rw [x3] at key
  have hfst : (Neck.shT (-hx) 0 x).1 = x.1 + hx := by simp [Neck.shT]
  rw [hfst, chiZ_one ⟨hx'.1.le, by linarith⟩, chiZ_one ⟨by linarith, by linarith⟩] at key
  have hb1 : βa β (glLength a) x.1 = 1 := hβ.one_of_le _ (by linarith)
  have hb2' : βa β (glLength b) (x.1 + hx) = 1 := hβ.one_of_le _ (by linarith)
  rw [hb1, hb2'] at key
  erw [e0, x5, Pi.sub_apply, x4]
  linarith

include ha ha2 hb hb2 hS hlen htw hx0 hy0 in
/-- **The `-` remainder of `η' - sdgSh ξ` is `-e` near the new disk at `y`**:
`v'' - v(· - h_y) = c - c''` on `(-S, 0)` for `S ≤ R(a'')/2 - 1` and
`S + h_y ≤ R(a)/2 - 1`. -/
theorem sdg_condN {S c c'' : ℝ} (hS1 : S ≤ glLength a / 2 - 1)
    (hS2 : S + hy ≤ glLength b / 2 - 1) {u v u'' v'' : H0}
    (hξ : ξ = (c, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v))
    (hη : η = (c'', qP δ h0 hmono 0 u'', qN δ h0 hmono 0 v'')) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo (-S) 0 → (vl (v'' - shH hy 0 v)) y = -(c'' - c) := by
  have hU := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ (two_le_glLength hb hb2)
    (glTwist b) c u v
  have hV := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ (two_le_glLength ha ha2)
    (glTwist a) c'' u'' v''
  rw [← hξ] at hU
  rw [← hη] at hV
  have hE := (sdg_solves_ne hβ ha ha2 hb hb2 hS).1 _ _ hU.symm hV.symm
  have hgb := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ (glLength b) (glLength b)
    (glTwist b) c u v
  have hga := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ (glLength a) (glLength a)
    (glTwist a) c'' u'' v''
  have hq := (measurePreserving_shT (-hx) 0).quasiMeasurePreserving
  have hgb' := hq.ae_eq_comp hgb
  have hRa := two_le_glLength ha ha2
  have hRb := two_le_glLength hb hb2
  have hX : ∀ᵐ x ∂cyl, x.1 ∈ Ioo (glLength a - S) (glLength a) →
      c'' + (vl v'') (Neck.shT (glLength a) (glTwist a) x) =
        c + (vl v) (Neck.shT hy 0 (Neck.shT (glLength a) (glTwist a) x)) := by
    filter_upwards [hE, hga, hgb'] with x x1 x2 x3 hx'
    simp only [mem_Ioo] at hx'
    have hxa : x.1 ∈ Ioo 0 (glLength a) := ⟨by linarith, hx'.2⟩
    have key := x1 hxa
    rw [x2] at key
    simp only [Function.comp] at x3
    rw [x3] at key
    have hfst : (Neck.shT (-hx) 0 x).1 = x.1 + hx := by simp [Neck.shT]
    rw [hfst, chiZ_one ⟨by linarith, hx'.2.le⟩, chiZ_one ⟨by linarith, by linarith⟩] at key
    have hb1 : βa β (glLength a) x.1 = 0 := hβ.zero_of_ge (by linarith)
    have hb2' : βa β (glLength b) (x.1 + hx) = 0 := hβ.zero_of_ge (by linarith)
    rw [hb1, hb2'] at key
    have hsh : Neck.shT (glLength b) (glTwist b) (Neck.shT (-hx) 0 x) =
        Neck.shT hy 0 (Neck.shT (glLength a) (glTwist a) x) := by
      simp only [Neck.shT, rot_rot, htw, hlen]
      refine Prod.ext ?_ ?_
      · simp only; ring
      · simp only [add_comm]
    rw [hsh] at key
    linarith
  have hq2 := (measurePreserving_shT (-glLength a) (-glTwist a)).quasiMeasurePreserving
  have hY := hq2.ae hX
  have e0 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) v'' (shH hy 0 v)
  filter_upwards [hY, ae_snd_mem, val_shH hy 0 v, Lp.coeFn_sub (valCLM (3 + 0)
      (Neck.δ_nonneg δ h0 hmono 0) v'') (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (shH hy 0 v))] with y y1 y2 y3 y4 hy'
  simp only [mem_Ioo] at hy'
  have hs := shT_shT' (R := glLength a) (ϑ := glTwist a) y2
  have hfst : (Neck.shT (-glLength a) (-glTwist a) y).1 = y.1 + glLength a := by
    simp [Neck.shT]
  have key := y1 (by rw [hfst]; constructor <;> linarith [hy'.1, hy'.2])
  rw [hs] at key
  erw [e0, y4, Pi.sub_apply, y3]
  linarith

end Solves

end GWMemoir
