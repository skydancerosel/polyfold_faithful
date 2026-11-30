import GWMemoir.GwIsoQIn

/-!
# The reading of a glued map at `a₀` in the logarithmic coordinates of the neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism, pp. 45–47) and the space `H^{3,δ₀}_c(S, u*TQ)` of p. 66, at the self-node of
`sphereNode`, for the reverse transition `(a, w) ↦ v` behind Theorem 3.22 (`gwIsoPr_RevSeq`).

The reverse preimages factor as `w ↦ Out' (Sh'_b (In' w)) + c(w)`.  This file gives the first
factor.  For `0 < |a₀| < 1/2` and `w ∈ H^{3,δ₀}_c` (level `0`) write `W_w : ℂ → E` for the lift
of the glued map `⊕_{a₀} η_w` (`gwIsoIS_W`; `i`-periodic and locally `H³` on `ℂ`) and
`c(w) = η_w(e₂)`.  With the cut-off `ρ = ρ_{S₁}` of `GWMemoir.GwIsoQIn`, the `k`-th coordinate
of the reading,

  `(s, t) ↦ ρ(s) · e_k*(W_w(s + it) - c(w))`,

lies in `H^{3,d}(ℝ × S¹)` for every weight `d ≥ 0`.  The reading does not depend on the moving
gluing parameter, so its bound need not be explicit: it is linear (the chosen elements are
unique) and continuous by the closed-graph criterion `gwIsoQ_continuous_of_ae`, since
`w ↦ (⊕_{a₀} η_w)(x)` and `w ↦ η_w(e₂)` are continuous on level `0`.

* `gwIsoQR_Wc`: `W_w - c(w)`, for any section; periodicity, linearity, `SobInvAt` on `ℂ`.
* `gwIsoQR_InF`: the coordinates of the reading; `gwIsoQR_InF_exists`: they lie in `H^{3,d}`.
* **`gwIsoQR_In`**: the bounded operator `H^{3,δ₀}_c → (H^{3,d})^n`, `n = dim E`;
  **`gwIsoQR_In_ae`**: its coordinates are the coordinates of the reading almost everywhere.
-/

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The lift of the glued map, minus the value at `e₂` -/

section Wc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) (β : ℝ → ℝ)

local notation "nE" => Module.finrank ℝ E

/-- **`W(ζ) - η(e₂)`**, with `W` the lift of `⊕_{a₀} η` to `ℂ`. -/
def gwIsoQR_Wc (η : S2 → E) (ζ : ℂ) : E :=
  gwIsoIS_W ha0 ha (fun x => gwIsoG_u β a₀ η x) ζ - η (pt 2)

variable {ha0 ha β}

lemma gwIsoQR_Wc_add_intI (η : S2 → E) (ζ : ℂ) (n : ℤ) :
    gwIsoQR_Wc ha0 ha β η (ζ + n * Complex.I) = gwIsoQR_Wc ha0 ha β η ζ := by
  simp only [gwIsoQR_Wc, gwIsoIS_W_add _ ζ _ (gwIsoIS_pi_intI n)]

lemma gwIsoQR_Wc_add (η η' : S2 → E) (ζ : ℂ) :
    gwIsoQR_Wc ha0 ha β (η + η') ζ = gwIsoQR_Wc ha0 ha β η ζ + gwIsoQR_Wc ha0 ha β η' ζ := by
  have e := congrFun (gwIsoIC_u_add (β := β) (a := a₀) η η')
    ((gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a₀) ζ))
  simp only [gwIsoQR_Wc, gwIsoIS_W, Pi.add_apply] at e ⊢
  rw [e]
  abel

lemma gwIsoQR_Wc_smul (c : ℝ) (η : S2 → E) (ζ : ℂ) :
    gwIsoQR_Wc ha0 ha β (c • η) ζ = c • gwIsoQR_Wc ha0 ha β η ζ := by
  have e := congrFun (gwIsoIC_u_smul (β := β) (a := a₀) c η)
    ((gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a₀) ζ))
  simp only [gwIsoQR_Wc, gwIsoIS_W, Pi.smul_apply] at e ⊢
  rw [e, smul_sub]

/-- **`W - η(e₂)` is locally `H³` at every point of `ℂ`.** -/
lemma gwIsoQR_Wc_sobInvAt (hβ : IsCutoff β) {η : S2 → E} (hη : GwIsoGSec η) (ζ : ℂ) :
    SobInvAt sobInv_Lℂ 3 (gwIsoQR_Wc ha0 ha β η) ζ := by
  have h := (gwIsoG_sobInvAt_lift ha0 ha hβ hη ζ).add (sobInvAt_const sobInv_Lℂ (-η (pt 2)) ζ)
  refine h.congr (Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply, gwIsoQR_Wc, sub_eq_add_neg]
  rfl

lemma gwIsoQR_Wc_continuous (hβ : IsCutoff β) {η : S2 → E} (hη : GwIsoGSec η) :
    Continuous (gwIsoQR_Wc ha0 ha β η) :=
  continuous_iff_continuousAt.2 fun ζ => (gwIsoQR_Wc_sobInvAt hβ hη ζ).1

/-- **The same on the strip**: `(s, t) ↦ W(s + it) - η(e₂)` is of class `SobInvAt 3`. -/
lemma gwIsoQR_Wc_sobInvAt_cyl (hβ : IsCutoff β) {η : S2 → E} (hη : GwIsoGSec η)
    (p : ℝ × ℝ) :
    SobInvAt saGL 3 (fun q : ℝ × ℝ => gwIsoQR_Wc ha0 ha β η ⟨q.1, q.2⟩) p := by
  have hL : ∀ q : ℝ × ℝ, sobInv_Lℂ q = ⟨q.1, q.2⟩ := fun q => by
    apply Complex.ext <;> simp [sobInv_Lℂ]
  have h := (gwIsoQR_Wc_sobInvAt (ha0 := ha0) (ha := ha) hβ hη (sobInv_Lℂ p)).comp (L₁ := saGL)
    (ψ := fun q => sobInv_Lℂ q) (φ := fun ζ => sobInv_Lℂ.symm ζ) (w := p) rfl
    (Eventually.of_forall fun q => ⟨sobInv_Lℂ.contDiff.contDiffAt, by simp,
      (sobInv_Lℂ.symm : ℂ →L[ℝ] ℝ × ℝ).differentiableAt⟩)
  refine h.congr (Eventually.of_forall fun q => ?_)
  simp only [comp_apply, hL]

end Wc

/-! ## 2. The coordinates of the reading -/

section InF

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) (β : ℝ → ℝ)

local notation "nE" => Module.finrank ℝ E

/-- **The `k`-th coordinate of the reading**, `(s, t) ↦ ρ_{S₁}(s) · e_k*(W(s + it) - η(e₂))`. -/
def gwIsoQR_InF (S₁ : ℝ) (η : S2 → E) (k : Fin nE) (p : ℝ × ℝ) : ℝ :=
  gwIsoQ_rho S₁ p.1 * crd k (gwIsoQR_Wc ha0 ha β η ⟨p.1, p.2⟩)

variable {ha0 ha β}

lemma gwIsoQR_InF_add (S₁ : ℝ) (η η' : S2 → E) (k : Fin nE) (p : ℝ × ℝ) :
    gwIsoQR_InF ha0 ha β S₁ (η + η') k p =
      gwIsoQR_InF ha0 ha β S₁ η k p + gwIsoQR_InF ha0 ha β S₁ η' k p := by
  simp only [gwIsoQR_InF, gwIsoQR_Wc_add, map_add, mul_add]

lemma gwIsoQR_InF_smul (S₁ c : ℝ) (η : S2 → E) (k : Fin nE) (p : ℝ × ℝ) :
    gwIsoQR_InF ha0 ha β S₁ (c • η) k p = c • gwIsoQR_InF ha0 ha β S₁ η k p := by
  simp only [gwIsoQR_InF, gwIsoQR_Wc_smul, map_smul, smul_eq_mul]
  ring

/-- The coordinates are `1`-periodic in `t`. -/
lemma gwIsoQR_InF_per (S₁ : ℝ) (η : S2 → E) (k : Fin nE) (s t : ℝ) (n : ℤ) :
    gwIsoQR_InF ha0 ha β S₁ η k (s, t + n) = gwIsoQR_InF ha0 ha β S₁ η k (s, t) := by
  have e : (⟨s, t + n⟩ : ℂ) = ⟨s, t⟩ + n * Complex.I := by
    apply Complex.ext <;> simp
  simp only [gwIsoQR_InF]
  rw [e, gwIsoQR_Wc_add_intI]

lemma gwIsoQR_InF_cont (hβ : IsCutoff β) (S₁ : ℝ) {η : S2 → E} (hη : GwIsoGSec η)
    (k : Fin nE) : Continuous (gwIsoQR_InF ha0 ha β S₁ η k) := by
  have hm : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  exact ((gwIsoQ_rho_contDiff S₁).continuous.comp continuous_fst).mul
    ((crdL k).continuous.comp ((gwIsoQR_Wc_continuous hβ hη).comp hm))

/-- **The coordinates of the reading lie in `H^{3,d}(ℝ × S¹)`**, for every `S₁` and every
weight `d ≥ 0` (`gwIsoIL_good_per`). -/
theorem gwIsoQR_InF_exists (hβ : IsCutoff β) (S₁ : ℝ) {η : S2 → E} (hη : GwIsoGSec η)
    (k : Fin nE) {d : ℝ} (hd : 0 ≤ d) :
    ∃ u : H 3 hd, (valCLM 3 hd u : ℝ × ℝ → ℝ) =ᵐ[cyl] gwIsoQR_InF ha0 ha β S₁ η k := by
  have hF0 : ∀ x : ℝ × ℝ, x.1 ∉ Icc (-(S₁ + 1)) (S₁ + 1) →
      gwIsoQR_InF ha0 ha β S₁ η k x = 0 :=
    fun x hx => by rw [gwIsoQR_InF, gwIsoQ_rho_zero_of_notMem hx, zero_mul]
  have hF : ∀ z, SobInvAt saGL 3 (gwIsoQR_InF ha0 ha β S₁ η k) z := fun z =>
    (gwIsoIR_sobInvAt_clm (gwIsoQR_Wc_sobInvAt_cyl hβ hη z) (crdL k)).smul
      (h := fun p : ℝ × ℝ => gwIsoQ_rho S₁ p.1)
      (Eventually.of_forall fun _ => ((gwIsoQ_rho_contDiff S₁).comp contDiff_fst).contDiffAt)
  exact gwIsoIL_good_per (fun s t n => gwIsoQR_InF_per S₁ η k s t n) hF0 hF hd

end InF

/-! ## 3. The reading as a bounded operator -/

section In

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A)
  {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "nE" => Module.finrank ℝ E

/-- The chosen element of `H^{3,d}`. -/
def gwIsoQR_InU (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (v : SE 0) (k : Fin nE) : H 3 hd :=
  (gwIsoQR_InF_exists (ha0 := ha0) (ha := ha) hβ S₁ (gwIsoG_sec_eta hD hS v) k hd).choose

lemma gwIsoQR_InU_ae (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (v : SE 0) (k : Fin nE) :
    (valCLM 3 hd (gwIsoQR_InU hD hS ha0 ha hβ S₁ hd v k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQR_InF ha0 ha β S₁ (gwIsoU_eta hD v) k :=
  (gwIsoQR_InF_exists (ha0 := ha0) (ha := ha) hβ S₁ (gwIsoG_sec_eta hD hS v) k hd).choose_spec

lemma gwIsoQR_InU_eq_of_ae (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (v : SE 0) (k : Fin nE)
    {u : H 3 hd}
    (hu : (valCLM 3 hd u : ℝ × ℝ → ℝ) =ᵐ[cyl] gwIsoQR_InF ha0 ha β S₁ (gwIsoU_eta hD v) k) :
    gwIsoQR_InU hD hS ha0 ha hβ S₁ hd v k = u :=
  valCLM_injective (Lp.ext ((gwIsoQR_InU_ae hD hS ha0 ha hβ S₁ hd v k).trans hu.symm))

/-- The `k`-th coordinate of the reading, as a linear map. -/
def gwIsoQR_InLin (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (k : Fin nE) : SE 0 →ₗ[ℝ] H 3 hd where
  toFun v := gwIsoQR_InU hD hS ha0 ha hβ S₁ hd v k
  map_add' v v' := by
    refine gwIsoQR_InU_eq_of_ae hD hS ha0 ha hβ S₁ hd _ k ((val_add_ae _ _).trans ?_)
    filter_upwards [gwIsoQR_InU_ae hD hS ha0 ha hβ S₁ hd v k,
      gwIsoQR_InU_ae hD hS ha0 ha hβ S₁ hd v' k] with p h2 h3
    rw [gwIsoQ_In_val_eq, gwIsoQ_In_val_eq, h2, h3, gwIsoIC_eta_add hD v v']
    exact (gwIsoQR_InF_add S₁ _ _ k p).symm
  map_smul' c v := by
    refine gwIsoQR_InU_eq_of_ae hD hS ha0 ha hβ S₁ hd _ k ((val_smul_ae _ _).trans ?_)
    filter_upwards [gwIsoQR_InU_ae hD hS ha0 ha hβ S₁ hd v k] with p h2
    rw [gwIsoQ_In_val_eq, h2, RingHom.id_apply, gwIsoIC_eta_smul hD c v]
    exact (gwIsoQR_InF_smul S₁ c _ k p).symm

/-- The point values of the reading depend continuously on `v`. -/
lemma gwIsoQR_InF_continuous (S₁ : ℝ) (k : Fin nE) (p : ℝ × ℝ) :
    Continuous fun v : SE 0 => gwIsoQR_InF ha0 ha β S₁ (gwIsoU_eta hD v) k p :=
  continuous_const.mul ((crdL k).continuous.comp
    ((gwIsoMix_continuous_glued hD β a₀ _).sub (gwIsoMix_evalCLM hD (pt 2)).continuous))

/-- The `k`-th coordinate of the reading, as a bounded operator (closed graph). -/
def gwIsoQR_InK (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (k : Fin nE) : SE 0 →L[ℝ] H 3 hd :=
  gwIsoQ_clmOfAe (gwIsoQR_InLin hD hS ha0 ha hβ S₁ hd k)
    (fun v => gwIsoQR_InF ha0 ha β S₁ (gwIsoU_eta hD v) k)
    (fun v => gwIsoQR_InU_ae hD hS ha0 ha hβ S₁ hd v k) (gwIsoQR_InF_continuous hD ha0 ha S₁ k)

/-- **The reading `In' : H^{3,δ₀}_c → (H^{3,d})^n`** (level `0`, `n = dim E`),
`w ↦ (ρ_{S₁}(s) · e_k*(W_w(s + it) - η_w(e₂)))_k`, with `W_w` the lift of `⊕_{a₀} η_w`: a
bounded operator independent of the moving gluing parameter. -/
def gwIsoQR_In (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) : SE 0 →L[ℝ] (Fin nE → H 3 hd) :=
  ContinuousLinearMap.pi fun k => gwIsoQR_InK hD hS ha0 ha hβ S₁ hd k

/-- **The coordinates of `In' w` are the coordinates of the reading almost everywhere.** -/
theorem gwIsoQR_In_ae (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d) (v : SE 0) (k : Fin nE) :
    (valCLM 3 hd (gwIsoQR_In hD hS ha0 ha hβ S₁ hd v k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQR_InF ha0 ha β S₁ (gwIsoU_eta hD v) k :=
  gwIsoQR_InU_ae hD hS ha0 ha hβ S₁ hd v k

end In

end GWMemoir
