import GWMemoir.GwIsoQRevIn
import GWMemoir.GwIsoQRevSh
import GWMemoir.GwIsoQOut

/-!
# The reverse preimage operators at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism `⊕_a : K_a → H³(S_a)`, pp. 45–47), Theorem 3.13 (pp. 69–70) and Appendix 5.1,
Theorem 5.1 (p. 137), for the reverse transition `(b, w) ↦ v` at the self-node of
`sphereNode` behind Theorem 3.22 (`gwIsoPr_RevSeq`).

For `(b, v)` in the core with `b ∈ W`, `w = w(b, v) ∈ K_{a₀}` satisfies
`⊕_{a₀} η_w ∘ φ_b = ⊕_b η_v`.  We give bounded operators `Q_b` on level `0` of `H^{3,δ₀}_c`,
depending on `b` through one family of Theorem 5.1, with `Q_b w(b, v) = v`:
`Q_b = Out_{a'} ∘ Sh'_{p'(b)} ∘ In' + V ∘ ev_{e₂}`, where

* `In' w` (`gwIsoQR_In`) is the tuple of coordinates of `ρ(s) (W(s + it) - η_w(e₂))`, `W` the
  lift of `⊕_{a₀} η_w`;
* `Sh'_p` (`gwIsoQR_Sh`) is the operator `u ↦ ρ_K(s) m_{R(p)}(s) (u ∘ ψ̄_p)` of Theorem 5.1; at
  `p'(b)` it composes with the inverse `C_b⁻¹` of the lift of `φ_b` and multiplies by the
  splicing weight `m_{R_b}`;
* `Out_{a'}` (`gwIsoQ_Out`) splices a tuple at a chosen auxiliary parameter `a'` with
  `R_{a'} ≥ R_b + 4`, so that its weight is `1` where `m_{R_b} ≠ 0` and its circle average
  vanishes;
* `V(c)` (`gwIsoQR_cst`) is the vector of the constant section `c`, and `ev_{e₂} w = η_w(e₂)`.

The constant is `η_w(e₂)`, which does not depend on `b`: for `w ∈ K_{a₀}` it is the circle
average of `⊕_{a₀} η_w` at the middle of the neck, and the circle average of
`⊕_{a₀} η_w ∘ φ_b` at the middle of the neck of `S_b` is the same number, by the rotation
invariance of circle integrals.

* `gwIsoQR_cstV_eta`: `η_{V(c)} = c`.
* **`gwIsoQR_Q_loc`**: `b ↦ Q_b` is bounded uniformly near every `a ∈ V` and strongly
  continuous at `a`.
* `gwIsoQR_rep_eq`: the representative of `Sh'_{p'(b)} (In' w)` is `m_{R_b}(Re ζ) (W(C_b⁻¹ ζ) -
  η_w(e₂))`.
* **`gwIsoQR_Q_eta`**: `η_{Q_b w}` is the splice of `W ∘ C_b⁻¹` with `η_w(e₂)` at the length
  `R_b`.
* `gwIsoQR_W_lift`, `gwIsoQR_c_shift`, `gwIsoQR_c_core`: the lift relation, the circle averages.
* **`gwIsoQR_Q_pre`**: `Q_b w(b, v) = v` for `(b, v)` in the core, `b ∈ W`.
* `gwIsoQR_exists_far`: auxiliary parameters `a'` with `R_{a'}` as large as we like.
* **`gwIsoQR_locRev`**: for `a ∈ W` with `|a| < a₁` there is a family `T` with
  `GwIsoQ_Loc T a` and `T_b w(b, v) = v` for `b` near `a` and `(b, v)` in the core.
* **`gwIsoQR_inv_bound`**: the locally uniform inverse bound `‖v‖ ≤ C ‖w(b, v)‖`.
-/

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Comp51

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Auxiliary facts -/

section Aux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The circle integral of a `1`-periodic map is invariant under rotation. -/
lemma gwIsoQR_int_shift {G : ℝ → E} (hper : ∀ t, G (t + 1) = G t) (d : ℝ) :
    ∫ t in Ioc (0 : ℝ) 1, G (t + d) = ∫ t in Ioc (0 : ℝ) 1, G t := by
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right G d, zero_add,
    show (1 : ℝ) + d = d + 1 by ring]
  have hP : Function.Periodic G 1 := hper
  have := hP.intervalIntegral_add_eq d 0
  rw [zero_add] at this
  exact this

/-- `∑_k c_k(X) e_k = X` for the coordinates `crd k` of the basis `Module.finBasis ℝ E`. -/
lemma gwIsoQR_sum_crd (X : E) : ∑ k, crd k X • Module.finBasis ℝ E k = X := by
  simp only [crd, Module.Basis.coord_apply]
  exact (Module.finBasis ℝ E).sum_repr X

variable {β : ℝ → ℝ}

/-- `m_{R'} m_R = m_R` for `0 ≤ R` and `R + 4 ≤ R'`. -/
lemma gwIsoQR_m_mul (hβ : IsCutoff β) {R R' : ℝ} (hR : 0 ≤ R) (hR' : R + 4 ≤ R') (x : ℝ) :
    gwIsoIS_m β R' x * gwIsoIS_m β R x = gwIsoIS_m β R x := by
  by_cases hx : |x| < R / 2 + 2
  · rw [gwIsoQR_m_one hβ (by linarith), one_mul]
  · rw [gwIsoQR_m_zero hβ hR (not_lt.1 hx), mul_zero]

/-- **Auxiliary parameters with long necks**: for every `X` and `0 < r₁ ≤ 1/2` there is `a' ≠ 0`
with `|a'| < r₁` and `R_{a'} ≥ X`. -/
lemma gwIsoQR_exists_far {r₁ : ℝ} (hr₁ : 0 < r₁) (X : ℝ) :
    ∃ a' : ℂ, a' ≠ 0 ∧ ‖a'‖ < r₁ ∧ X ≤ glLength a' := by
  set r : ℝ := min (r₁ / 2) (1 / (|X| + 4)) with hr
  have hX : 0 < |X| + 4 := by positivity
  have hr0 : 0 < r := lt_min (by linarith) (by positivity)
  have hr1 : r < r₁ := (min_le_left _ _).trans_lt (by linarith)
  have hr2 : |X| + 4 ≤ r⁻¹ := by
    rw [le_inv_comm₀ hX hr0]
    exact (min_le_right _ _).trans (by rw [one_div])
  have hn : ‖((r : ℝ) : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  refine ⟨(r : ℂ), Complex.ofReal_ne_zero.2 hr0.ne', by rw [hn]; exact hr1, ?_⟩
  rw [glLength, expProfile, hn]
  have h1 := Real.add_one_le_exp r⁻¹
  have h2 := Real.exp_one_lt_d9
  have h3 := le_abs_self X
  linarith

end Aux

/-! ## 2. The constant sections and the operators `Q_b` -/

section Op

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "nE" => Module.finrank ℝ E
local notation "Z" => Fin (Module.finrank ℝ E) → H 3 (le_refl (0 : ℝ))

lemma gwIsoQR_const_sob (c : E) (x : (gwIsoT_surf ha0 (ha)).S) :
    SobInvHloc 3 (fun _ : (gwIsoT_surf ha0 (ha)).S => c) x :=
  sobInvAt_const sobInv_LE2 c _

/-- **The vector of the constant section `c`**, spliced at `a₀`. -/
def gwIsoQR_cstV (c : E) : SE 0 :=
  gwIsoIC_vec hD hS hF hβ ha0 ha1 (gwIsoQR_const_sob hF ha0 ha1 c)

/-- **`η_{V(c)}` is the constant section `c`.** -/
theorem gwIsoQR_cstV_eta (c : E) :
    gwIsoU_eta hD (gwIsoQR_cstV hD hS hF hβ ha0 ha1 c) = fun _ => c := by
  rw [gwIsoQR_cstV, gwIsoIC_eta_vec]
  have hc : gwIsoIS_c ha0 (ha) (fun _ : (gwIsoT_surf ha0 (ha)).S => c) = c := by
    simp [gwIsoIS_c, gwIsoIS_W]
  funext y
  unfold gwIsoIS_eta
  split_ifs
  · exact hc
  · simp [gwIsoIS_hat, hc, gwIsoIS_W]

/-- `c ↦ V(c)`, a linear map. -/
def gwIsoQR_cstL : E →ₗ[ℝ] SE 0 where
  toFun := gwIsoQR_cstV hD hS hF hβ ha0 ha1
  map_add' c c' := gwIsoU_eta_inj hD (by
    rw [gwIsoIC_eta_add, gwIsoQR_cstV_eta, gwIsoQR_cstV_eta, gwIsoQR_cstV_eta]
    rfl)
  map_smul' r c := gwIsoU_eta_inj hD (by
    rw [RingHom.id_apply, gwIsoIC_eta_smul, gwIsoQR_cstV_eta, gwIsoQR_cstV_eta]
    rfl)

/-- **`c ↦ V(c)`, a bounded linear map** (`E` is finite dimensional). -/
def gwIsoQR_cst : E →L[ℝ] SE 0 :=
  LinearMap.toContinuousLinearMap (gwIsoQR_cstL hD hS hF hβ ha0 ha1)

lemma gwIsoQR_cst_eta (c : E) :
    gwIsoU_eta hD (gwIsoQR_cst hD hS hF hβ ha0 ha1 c) = fun _ => c :=
  gwIsoQR_cstV_eta hD hS hF hβ ha0 ha1 c

/-- **The tuple** `Sh'_{p'(b)} (In' w)`. -/
def gwIsoQR_tup (ε K : ℝ) (b : ℂ) : SE 0 →L[ℝ] Z :=
  (gwIsoQR_Sh (gwIsoT_P a₀).L ε K K β 3 (le_refl (0 : ℝ)) (Fin nE) (gwIsoQR_pp a₀ b)).comp
    (gwIsoQR_In hD hS ha0 (ha) hβ (gwIsoT_P a₀).L (le_refl (0 : ℝ)))

/-- **The reverse preimage operator** `Q_b = Out_{a'} ∘ Sh'_{p'(b)} ∘ In' + V ∘ ev_{e₂}`, with an
auxiliary parameter `a'`, the cut-off length `K` and `ε > 0`. -/
def gwIsoQR_Q {a' : ℂ} (ha0' : a' ≠ 0) (ha1' : ‖a'‖ < gwIsoKP_a1 A hF) (ε K : ℝ) (b : ℂ) :
    SE 0 →L[ℝ] SE 0 :=
  (gwIsoQ_Out hD hS hF hβ ha0' ha1' (le_refl (0 : ℝ))).comp
      ((gwIsoQR_Sh (gwIsoT_P a₀).L ε K K β 3 (le_refl (0 : ℝ)) (Fin nE)
        (gwIsoQR_pp a₀ b)).comp (gwIsoQR_In hD hS ha0 (ha) hβ (gwIsoT_P a₀).L (le_refl (0 : ℝ)))) +
    (gwIsoQR_cst hD hS hF hβ ha0 ha1).comp (gwIsoMix_evalCLM hD (pt 2))

lemma gwIsoQR_Q_apply {a' : ℂ} (ha0' : a' ≠ 0) (ha1' : ‖a'‖ < gwIsoKP_a1 A hF) (ε K : ℝ)
    (b : ℂ) (w : SE 0) :
    gwIsoQR_Q hD hS hF hβ ha0 ha1 ha0' ha1' ε K b w =
      gwIsoQ_Out hD hS hF hβ ha0' ha1' (le_refl (0 : ℝ))
          (gwIsoQR_tup hD hS hF hβ ha0 ha1 ε K b w) +
        gwIsoQR_cst hD hS hF hβ ha0 ha1 (gwIsoU_eta hD w (pt 2)) := rfl

/-- **`b ↦ Q_b` is bounded uniformly near every `a ∈ V` and strongly continuous at `a`.** -/
theorem gwIsoQR_Q_loc {a' : ℂ} (ha0' : a' ≠ 0) (ha1' : ‖a'‖ < gwIsoKP_a1 A hF) {ε : ℝ}
    (hε : 0 < ε) (K : ℝ) {a : ℂ} (haV : a ∈ gwIsoPa_V a₀) :
    GwIsoQ_Loc (gwIsoQR_Q hD hS hF hβ ha0 ha1 ha0' ha1' ε K) a := by
  have h1 := gwIsoQ_loc_param (gwIsoQR_Sh_loc K K 3 (le_refl (0 : ℝ))
    (gwIsoT_L_pos (gwIsoT_P a₀)) hε hβ (Fin nE) (gwIsoQR_pp_mem_B a₀ a))
    (gwIsoQR_continuousAt_pp haV)
  exact gwIsoQ_loc_add (gwIsoQ_loc_comp h1 _ _) (gwIsoQ_loc_const _ a)

end Op

/-! ## 3. The representative of the tuple and `η` of `Q_b w` -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF) {ε K : ℝ}

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "nE" => Module.finrank ℝ E

/-- **The representative of the tuple**: `ζ ↦ b_p(ζ) ρ(ψ_p(ζ)₁) (W(ψ_p(ζ)) - η_w(e₂))`, with
`p = p'(b)`. -/
theorem gwIsoQR_rep_tup (hε : 0 < ε) (b : ℂ) (w : SE 0) (ζ : ℂ) :
    gwIsoQ_rep (gwIsoQR_tup hD hS hF hβ ha0 ha1 ε K b w) ζ =
      gwIsoQR_coef (gwIsoT_P a₀).L ε K β (gwIsoQR_pp a₀ b) (ζ.re, ζ.im) •
        (gwIsoQ_rho (gwIsoT_P a₀).L
            (gwIsoQ_Psi (gwIsoT_P a₀).L 0 K 0 (gwIsoQR_pp a₀ b) (ζ.re, ζ.im)).1 •
          gwIsoQR_Wc ha0 (ha) β (gwIsoU_eta hD w)
            ⟨(gwIsoQ_Psi (gwIsoT_P a₀).L 0 K 0 (gwIsoQR_pp a₀ b) (ζ.re, ζ.im)).1,
              (gwIsoQ_Psi (gwIsoT_P a₀).L 0 K 0 (gwIsoQR_pp a₀ b) (ζ.re, ζ.im)).2⟩) := by
  set LP := (gwIsoT_P a₀).L
  set p := gwIsoQR_pp a₀ b
  set ψ : ℝ × ℝ → ℝ × ℝ := fun x => gwIsoQ_Psi LP 0 K 0 p x with hψ
  set η := gwIsoU_eta hD w
  have hL : 0 < LP := gwIsoT_L_pos _
  have hp : p ∈ gwIsoQ_B := gwIsoQR_pp_mem_B a₀ b
  have hη : GwIsoGSec η := gwIsoG_sec_eta hD hS w
  set F : Fin nE → ℝ × ℝ → ℝ := fun k x =>
    gwIsoQR_coef LP ε K β p x * gwIsoQR_InF ha0 (ha) β LP η k (ψ x) with hFdef
  have hae : ∀ k, (H.val (gwIsoQR_tup hD hS hF hβ ha0 ha1 ε K b w k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      F k := by
    intro k
    have e1 := gwIsoQR_ShH_ae K K 3 (le_refl (0 : ℝ)) hL hε hβ hp
      (gwIsoQR_In hD hS ha0 (ha) hβ LP (le_refl (0 : ℝ)) w k)
    have e2 := gwIsoQR_comp_ae K hL hε hβ hp
      (gwIsoQR_In_ae hD hS ha0 (ha) hβ LP (le_refl (0 : ℝ)) w k)
    filter_upwards [e1, e2] with x h1 h2
    refine h1.trans ?_
    simp only [hFdef]
    rw [h2]
    congr 1
    obtain ⟨n, hn⟩ := rot_int 0 (ψ x).2
    change gwIsoQR_InF ha0 (ha) β LP η k ((ψ x).1, rot 0 (ψ x).2) = _
    rw [hn, sub_zero]
    exact gwIsoQR_InF_per LP η k _ _ n
  have hψc : Continuous ψ :=
    (gwIsoQR_c51Hyp (K := K) (β := β) K hL hε hβ).smooth_Ψ.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hFc : ∀ k, Continuous (F k) := fun k =>
    ((gwIsoQR_coef_contDiff hε hβ).continuous.comp (continuous_const.prodMk continuous_id)).mul
      ((gwIsoQR_InF_cont hβ LP hη k).comp hψc)
  have hper : ∀ k, ∀ s t : ℝ, F k (s, t + 1) = F k (s, t) := by
    intro k s t
    have e : ψ (s, t + 1) = ((ψ (s, t)).1, (ψ (s, t)).2 + ((1 : ℤ) : ℝ)) := by
      simp only [hψ, gwIsoQ_Psi]
      ext <;> simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero] <;> ring
    have h1 : gwIsoQR_InF ha0 (ha) β LP η k ((ψ (s, t)).1, (ψ (s, t)).2 + ((1 : ℤ) : ℝ)) =
        gwIsoQR_InF ha0 (ha) β LP η k ((ψ (s, t)).1, (ψ (s, t)).2) :=
      gwIsoQR_InF_per LP η k _ _ 1
    simp only [hFdef]
    rw [e]
    exact congrArg₂ (· * ·) rfl h1
  rw [gwIsoQ_rep_eq_band _ isOpen_univ (fun k => (hFc k).continuousOn)
    (fun k s _ t => hper k s t) hae (mem_univ _)]
  simp only [hFdef, gwIsoQR_InF]
  set c := gwIsoQR_coef LP ε K β p (ζ.re, ζ.im)
  set r := gwIsoQ_rho LP (ψ (ζ.re, ζ.im)).1
  set X := gwIsoQR_Wc ha0 (ha) β η ⟨(ψ (ζ.re, ζ.im)).1, (ψ (ζ.re, ζ.im)).2⟩
  have e : ∀ k, (c * (r * crd k X)) • Module.finBasis ℝ E k =
      (c * r) • (crd k X • Module.finBasis ℝ E k) := fun k => by
    rw [smul_smul]; ring_nf
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.smul_sum, gwIsoQR_sum_crd, smul_smul]

/-- **The representative of the tuple, explicitly**: for `b ∈ W`, `2ε ≤ p'(b)₁` and
`R_b/2 + 2 ≤ K`, it is `m_{R_b}(Re ζ) (W(C_b⁻¹ ζ) - η_w(e₂))`. -/
theorem gwIsoQR_rep_eq (hε : 0 < ε) {b : ℂ} (hbW : b ∈ gwIsoPa_W a₀)
    (hb : 2 * ε ≤ (gwIsoQR_pp a₀ b).1) (hK : glLength b / 2 + 2 ≤ K) (w : SE 0) (ζ : ℂ) :
    gwIsoQ_rep (gwIsoQR_tup hD hS hF hβ ha0 ha1 ε K b w) ζ =
      gwIsoIS_m β (glLength b) ζ.re •
        gwIsoQR_Wc ha0 (ha) β (gwIsoU_eta hD w)
          (gwIsoO_C (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)) (gwIsoT_P a₀) ζ) := by
  rw [gwIsoQR_rep_tup hD hS hF hβ ha0 ha1 hε b w ζ]
  have hb0 := gwIsoPa_W_ne hbW
  have h4 := four_lt_glLength hb0 hbW.2.1
  have hQL : (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L = glLength b + 2 := by
    rw [gwIsoO_P_L ha0 (ha) hbW.2.2, gwIsoPa_shape_re]; ring
  have hlen : gwIsoQR_len (gwIsoT_P a₀).L ε (gwIsoQR_pp a₀ b).1 = glLength b := by
    rw [gwIsoQR_len_pp hε hb, hQL]; ring
  have hPL := gwIsoT_L_pos (gwIsoT_P a₀)
  have hQ := gwIsoT_L_pos (gwIsoO_P a₀ (gwIsoPa_shape a₀ b))
  simp only [gwIsoQR_coef, hlen]
  by_cases hz : |ζ.re| < glLength b / 2 + 2
  · have hzK : |ζ.re| ≤ K := by linarith
    rw [gwIsoQ_rho_one hzK, one_mul, gwIsoQR_Psi_band a₀ b K hzK]
    have hC : |(gwIsoO_C (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)) (gwIsoT_P a₀) ζ).re| ≤
        (gwIsoT_P a₀).L := by
      rw [gwIsoO_C_re, abs_div, abs_mul, abs_of_pos hPL, abs_of_pos hQ, div_le_iff₀ hQ]
      have : |ζ.re| ≤ (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L := by rw [hQL]; linarith
      nlinarith
    simp only [gwIsoQ_rho_one hC, one_smul, Complex.eta]
  · rw [gwIsoQR_m_zero hβ (by linarith) (not_lt.1 hz), mul_zero, zero_smul, zero_smul]

/-- The circle averages of the tuple at the middle of the neck of `a'` vanish for
`R_b + 2 ≤ R_{a'}`. -/
theorem gwIsoQR_cst_tup (hε : 0 < ε) {b : ℂ} (hbW : b ∈ gwIsoPa_W a₀)
    (hb : 2 * ε ≤ (gwIsoQR_pp a₀ b).1) (hK : glLength b / 2 + 2 ≤ K) {a' : ℂ}
    (hR' : glLength b + 2 ≤ glLength a') (w : SE 0) :
    gwIsoQ_Out_cst (le_refl (0 : ℝ)) ((glLength a' + 2) / 2)
      (gwIsoQR_tup hD hS hF hβ ha0 ha1 ε K b w) = 0 := by
  have h4 := four_lt_glLength (gwIsoPa_W_ne hbW) hbW.2.1
  rw [gwIsoQ_Out_cst_eq]
  have e : ∀ t : ℝ,
      gwIsoQ_rep (gwIsoQR_tup hD hS hF hβ ha0 ha1 ε K b w) ⟨(glLength a' + 2) / 2, t⟩ = 0 :=
    fun t => by
      rw [gwIsoQR_rep_eq hD hS hF hβ ha0 ha1 hε hbW hb hK w,
        gwIsoQR_m_zero hβ (by linarith) (by
          change glLength b / 2 + 2 ≤ |(glLength a' + 2) / 2|
          rw [abs_of_nonneg (by linarith)]; linarith), zero_smul]
  simp only [e, integral_zero]

/-- **`η` of `Q_b w`**: the splice of `W ∘ C_b⁻¹` with `η_w(e₂)` at the length `R_b`, for
`b ∈ W`, `2ε ≤ p'(b)₁`, `R_b/2 + 2 ≤ K` and `R_b + 4 ≤ R_{a'}`. -/
theorem gwIsoQR_Q_eta {a' : ℂ} (ha0' : a' ≠ 0) (ha1' : ‖a'‖ < gwIsoKP_a1 A hF) (hε : 0 < ε)
    {b : ℂ} (hbW : b ∈ gwIsoPa_W a₀) (hb : 2 * ε ≤ (gwIsoQR_pp a₀ b).1)
    (hK : glLength b / 2 + 2 ≤ K) (hR' : glLength b + 4 ≤ glLength a') (w : SE 0) :
    gwIsoU_eta hD (gwIsoQR_Q hD hS hF hβ ha0 ha1 ha0' ha1' ε K b w) =
      gwIsoQ_spl β (glLength b) (gwIsoU_eta hD w (pt 2))
        (fun ζ => gwIsoIS_W ha0 (ha) (fun x => gwIsoG_u β a₀ (gwIsoU_eta hD w) x)
          (gwIsoO_C (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)) (gwIsoT_P a₀) ζ)) := by
  have h4 := four_lt_glLength (gwIsoPa_W_ne hbW) hbW.2.1
  rw [gwIsoQR_Q_apply, gwIsoIC_eta_add, gwIsoQ_Out_eta, gwIsoQR_cst_eta,
    gwIsoQR_cst_tup hD hS hF hβ ha0 ha1 hε hbW hb hK (by linarith)]
  funext y
  change gwIsoQ_spl β (glLength a') 0 (gwIsoQ_rep (gwIsoQR_tup hD hS hF hβ ha0 ha1 ε K b w)) y +
    gwIsoU_eta hD w (pt 2) = _
  by_cases hy : y = pt 2 ∨ y = -pt 2
  · rcases hy with rfl | rfl
    · rw [gwIsoQ_spl_pt2, gwIsoQ_spl_pt2, zero_add]
    · rw [gwIsoQ_spl_neg, gwIsoQ_spl_neg, zero_add]
  · push Not at hy
    rw [gwIsoQ_spl_of_ne _ _ hy.1 hy.2, gwIsoQ_spl_of_ne _ _ hy.1 hy.2]
    simp only [gwIsoQ_splHat, zero_add, sub_zero]
    rw [gwIsoQR_rep_eq hD hS hF hβ ha0 ha1 hε hbW hb hK w, smul_smul,
      gwIsoQR_m_mul hβ (by linarith) hR']
    unfold gwIsoQR_Wc
    abel

end Rep

/-! ## 4. The preimage identity `Q_b w(b, v) = v` -/

section Pre

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "WW" => gwIsoPb_w S j hD hF hβ ha0 ha1
local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)

/-- **The lift relation**: if `⊕_{a₀} η_w ∘ φ_b = ⊕_b η_v`, the lift of `⊕_b η_v` is the lift of
`⊕_{a₀} η_w` composed with `C_b⁻¹ = gwIsoO_C Q P`. -/
theorem gwIsoQR_W_lift {b : ℂ} (hbW : b ∈ gwIsoPa_W a₀) {v w : SE 0}
    (hpre : gwIsoMixU_Pre (β := β) hD hF ha0 ha1 hbW v w) (ξ : ℂ) :
    gwIsoIS_W (gwIsoPa_W_ne hbW) hbW.2.1 (fun x => gwIsoG_u β b (gwIsoU_eta hD v) x) ξ =
      gwIsoIS_W ha0 (ha) (fun x => gwIsoG_u β a₀ (gwIsoU_eta hD w) x)
        (gwIsoO_C (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)) (gwIsoT_P a₀) ξ) := by
  have e := gwIsoMix_isoShape_lift ha0 (ha) (gwIsoPa_W_ne hbW) hbW.2.1
    (gwIsoO_C (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)) (gwIsoT_P a₀) ξ)
  rw [gwIsoO_C_C] at e
  simp only [gwIsoIS_W]
  rw [e]
  exact (hpre _).symm

/-- **The circle averages agree**: under the same relation, the circle average of `⊕_b η_v` at
the middle of the neck of `S_b` is that of `⊕_{a₀} η_w` at the middle of the neck of
`S_{a₀}` (rotation invariance of circle integrals). -/
theorem gwIsoQR_c_shift {b : ℂ} (hbW : b ∈ gwIsoPa_W a₀) {v w : SE 0}
    (hpre : gwIsoMixU_Pre (β := β) hD hF ha0 ha1 hbW v w) :
    gwIsoIS_c (gwIsoPa_W_ne hbW) hbW.2.1 (fun x => gwIsoG_u β b (gwIsoU_eta hD v) x) =
      gwIsoIS_c ha0 (ha) (fun x => gwIsoG_u β a₀ (gwIsoU_eta hD w) x) := by
  have hb0 := gwIsoPa_W_ne hbW
  have hQL : (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L = glLength b + 2 := by
    rw [gwIsoO_P_L ha0 (ha) hbW.2.2, gwIsoPa_shape_re]; ring
  have hPb : (gwIsoT_P b).L = (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L := by
    rw [gwIsoT_P_L hb0 hbW.2.1, hQL]
  have hQ := gwIsoT_L_ne (gwIsoO_P a₀ (gwIsoPa_shape a₀ b))
  set G : ℝ → E := fun t => gwIsoIS_W ha0 (ha) (fun x => gwIsoG_u β a₀ (gwIsoU_eta hD w) x)
    ⟨(gwIsoT_P a₀).L / 2, t⟩ with hGdef
  have hG : ∀ t, G (t + 1) = G t := fun t => by
    have e : (⟨(gwIsoT_P a₀).L / 2, t + 1⟩ : ℂ) = ⟨(gwIsoT_P a₀).L / 2, t⟩ + Complex.I := by
      apply Complex.ext <;> simp
    simp only [hGdef]
    rw [e, gwIsoIS_W_add _ _ _ gwIsoIS_pi_I]
  unfold gwIsoIS_c
  rw [← gwIsoQR_int_shift hG ((gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L / 2 *
    ((gwIsoT_P a₀).ϑ - (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).ϑ) /
      (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [gwIsoQR_W_lift hD hF ha0 ha1 hbW hpre]
  simp only [hGdef]
  congr 1
  apply Complex.ext
  · rw [gwIsoO_C_re, hPb]; field_simp
  · rw [gwIsoO_C_im, hPb]

include hS hδ0 in
/-- **On `K_{a₀}` the constant is the circle average**: for `π_{a₀} w = w`, the circle average of
`⊕_{a₀} η_w` at the middle of the neck is `η_w(e₂)`. -/
theorem gwIsoQR_c_core {w : SE 0} (hw : gwIsoLS_proj S j hβ hF hD a₀ w = w) :
    gwIsoIS_c ha0 (ha) (fun x => gwIsoG_u β a₀ (gwIsoU_eta hD w) x) = gwIsoU_eta hD w (pt 2) := by
  have hf := gwIsoG_sobInvHloc ha0 (ha) hβ (gwIsoG_sec_eta hD hS w)
  have hwK : (a₀, w) ∈ KK := ⟨show ‖a₀‖ < gwIsoKP_a1 A hF from ha1, hw⟩
  have e := gwIsoLI_eta_inj S hβ hD hS hF hδ0 ha0 hwK
    (gwIsoIC_core S j hD hS hF hβ ha0 ha1 hf hδ0)
    (funext fun x => (gwIsoIC_glued hD hS hF hβ ha0 ha1 hf x).symm)
  conv_rhs => rw [e]
  rw [gwIsoIC_eta_vec, gwIsoIS_eta_pt2]

/-- **The preimage identity**: for `(b, v)` in the core with `b ∈ W`, `2ε ≤ p'(b)₁`,
`R_b/2 + 2 ≤ K` and `R_b + 4 ≤ R_{a'}`, `Q_b w(b, v) = v`. -/
theorem gwIsoQR_Q_pre {a' : ℂ} (ha0' : a' ≠ 0) (ha1' : ‖a'‖ < gwIsoKP_a1 A hF) {ε K : ℝ}
    (hε : 0 < ε) {b : ℂ} (hbW : b ∈ gwIsoPa_W a₀) (hb : 2 * ε ≤ (gwIsoQR_pp a₀ b).1)
    (hK : glLength b / 2 + 2 ≤ K) (hR' : glLength b + 4 ≤ glLength a') {v : SE 0}
    (hv : (b, v) ∈ KK) :
    gwIsoQR_Q hD hS hF hβ ha0 ha1 ha0' ha1' ε K b (WW (b, v)) = v := by
  obtain ⟨hW', hproj, hpre⟩ := gwIsoPb_w_spec S j hD hF hβ ha0 ha1
    (gwIsoMix_mem_D S j hD hS hF hδ0 hβ ha0 ha1 hbW v)
  have hb0 := gwIsoPa_W_ne hbW
  have hb1 : ‖b‖ < gwIsoKP_a1 A hF := hv.1
  have hf := gwIsoG_sobInvHloc hb0 (gwIsoKP_a1_half hF hb1) hβ (gwIsoG_sec_eta hD hS v)
  have e1 : gwIsoQR_Q hD hS hF hβ ha0 ha1 ha0' ha1' ε K b (WW (b, v)) =
      gwIsoIC_vec hD hS hF hβ hb0 hb1 hf := by
    refine gwIsoU_eta_inj hD ?_
    rw [gwIsoQR_Q_eta hD hS hF hβ ha0 ha1 ha0' ha1' hε hbW hb hK hR', gwIsoIC_eta_vec,
      ← gwIsoQ_spl_eta, gwIsoQR_c_shift hD hF ha0 ha1 hbW hpre,
      gwIsoQR_c_core S j hD hS hF hδ0 hβ ha0 ha1 hproj]
    congr 1
    funext ξ
    exact (gwIsoQR_W_lift hD hF ha0 ha1 hbW hpre ξ).symm
  rw [e1]
  exact gwIsoLI_eta_inj S hβ hD hS hF hδ0 hb0 (gwIsoIC_core S j hD hS hF hβ hb0 hb1 hf hδ0) hv
    (funext fun x => gwIsoIC_glued hD hS hF hβ hb0 hb1 hf x)

/-- `R_a = φ(|a|)` is continuous at every `a ≠ 0`. -/
lemma gwIsoQR_continuousAt_glLength {a : ℂ} (hne : a ≠ 0) : ContinuousAt glLength a := by
  change ContinuousAt (fun b : ℂ => Real.exp ‖b‖⁻¹ - Real.exp 1) a
  exact (Real.continuous_exp.continuousAt.comp
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hne))).sub continuousAt_const

include hS in
/-- **The reverse family at a point `a ∈ W` with `|a| < a₁`**: there is a family `T` of bounded
operators on level `0`, bounded uniformly near `a` and strongly continuous at `a`, with
`T_b w(b, v) = v` for every `b` near `a` and `(b, v)` in the core. -/
theorem gwIsoQR_locRev {a : ℂ} (haW : a ∈ gwIsoPa_W a₀) :
    ∃ T : ℂ → SE 0 →L[ℝ] SE 0, GwIsoQ_Loc T a ∧
      ∀ᶠ b in 𝓝 a, ∀ v : SE 0, (b, v) ∈ KK → T b (WW (b, v)) = v := by
  set ε : ℝ := (gwIsoQR_pp a₀ a).1 / 4 with hεdef
  have hpa : 0 < (gwIsoQR_pp a₀ a).1 := gwIsoQR_pp_mem_B a₀ a
  have hε : 0 < ε := by positivity
  obtain ⟨a', ha0', ha1', hR'⟩ := gwIsoQR_exists_far (gwIsoKP_a1_pos hF) (glLength a + 5)
  refine ⟨gwIsoQR_Q hD hS hF hβ ha0 ha1 ha0' ha1' ε (glLength a / 2 + 3),
    gwIsoQR_Q_loc hD hS hF hβ ha0 ha1 ha0' ha1' hε _ haW.1, ?_⟩
  have hpc : ∀ᶠ b in 𝓝 a, 2 * ε < (gwIsoQR_pp a₀ b).1 :=
    (continuous_fst.continuousAt.comp (gwIsoQR_continuousAt_pp haW.1)).eventually
      (lt_mem_nhds (show 2 * ε < (gwIsoQR_pp a₀ a).1 by rw [hεdef]; linarith))
  have hgc : ∀ᶠ b in 𝓝 a, glLength b < glLength a + 1 :=
    (gwIsoQR_continuousAt_glLength (gwIsoPa_W_ne haW)).eventually (gt_mem_nhds (by linarith))
  filter_upwards [hpc, hgc, (gwIsoPa_isOpen_W a₀).mem_nhds haW] with b hb1 hb2 hbW v hv
  simp only [mem_ofPred_eq] at hb1 hb2
  exact gwIsoQR_Q_pre S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hε hbW hb1.le (by linarith)
    (by linarith) hv

include hS in
/-- **The locally uniform inverse bound**: for `a ∈ W` there is `C` with `‖v‖ ≤ C ‖w(b, v)‖` for
`b` near `a` and `(b, v)` in the core. -/
theorem gwIsoQR_inv_bound {a : ℂ} (haW : a ∈ gwIsoPa_W a₀) :
    ∃ C : ℝ, ∀ᶠ b in 𝓝 a, ∀ v : SE 0, (b, v) ∈ KK → ‖v‖ ≤ C * ‖WW (b, v)‖ := by
  obtain ⟨T, ⟨⟨C, hC⟩, -⟩, hT⟩ := gwIsoQR_locRev S j hD hS hF hδ0 hβ ha0 ha1 haW
  refine ⟨C, ?_⟩
  filter_upwards [hC, hT] with b hb hb' v hv
  calc ‖v‖ = ‖T b (WW (b, v))‖ := by rw [hb' v hv]
    _ ≤ ‖T b‖ * ‖WW (b, v)‖ := (T b).le_opNorm _
    _ ≤ C * ‖WW (b, v)‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end Pre

end GWMemoir
