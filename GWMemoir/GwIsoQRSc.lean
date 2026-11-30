import GWMemoir.GwIsoQRScIn
import GWMemoir.GwIsoQWSc

/-!
# The reverse transition at the self-node is sc-smooth in `(b, w)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 43–47),
§3.1 (p. 66), Appendix 5.1, Theorem 5.1 (p. 137) and Theorem 3.13 (pp. 69–70), for the mixed
pair `(Ψ, Ψ') = (gwIsoLF_unif, gwIsoO_unif)` at the self-node of `sphereNode`.

The reverse preimage operators of `GWMemoir.GwIsoQRevOp` are
`Q_b = Out_{a'} ∘ Sh'_{p'(b)} ∘ In' + V ∘ ev_{e₂}` on level `0` of `SE = H^{3,δ₀}_c`, with an
auxiliary parameter `a'`, `ε > 0` and a cut-off length `K`.  Let `E'_m = H^{3+m,δ'_m}(ℝ × S¹)`
(`Zs δ' h0' hmono' 3`, any strictly increasing weights `δ'_m ≥ 0`).  On the scales:

* `In'_k = gwIsoQRS_InSc : SE → E'` and the constant term `gwIsoQRS_CstSc : SE → SE` are
  sc-operators independent of `b` (`GWMemoir.GwIsoQRScIn`);
* `Out_{a'}` of the coordinate `k` is the sc-operator `gwIsoQOS_OutSc` at `a'`;
* `Sh'_p = gwIsoQRS_ShSc`, the family `u ↦ ρ_K(s) m_{R(p)}(s) (u ∘ ψ̄_p)` of Theorem 5.1, is in
  the class `IsScFam n` on `{p₁ > 0}` (`c51_isScFam`), and the parameter `p'(b)` is `C^∞` on
  `W` (`gwIsoQRS_pp_contDiffOn`), so `b ↦ Sh'_{p'(b)}` is in the class on `W`.

The level `0` value of the assembled family is `Q_b` itself, although `Q_b` is built at the
weight `0` and the family at the weight `δ'_0`: the splicing `Out_{a'}` only sees the continuous
representative of a tuple, and the two tuples have the same representative
(`gwIsoQRS_rep_congr`).

The parameters can be taken uniform on all of `W`: there `|R_b - R_{a₀}| < 1/4`, so
`ε = L₀/4`, `K = R_{a₀}/2 + 3` and any `a'` with `R_{a'} ≥ R_{a₀} + 5` meet the conditions of
`gwIsoQR_Q_pre` at every `b ∈ W`.  No localization is needed.

* `gwIsoQRS_ShSc_isScFam`, `gwIsoQRS_pp_contDiffOn`, `gwIsoQRS_ShB_isScFam`.
* `gwIsoQRS_fam`, **`gwIsoQRS_fam_isScFam`**: `b ↦ ∑_k Out_{a',k} ∘ Sh'_{p'(b)} ∘ In'_k + V ∘ ev`
  is in the class `IsScFam n` on `W`, for every `n`.
* **`gwIsoQRS_fam_zero`**: its level `0` is `Q_b`, for every `b`.
* **`gwIsoQRS_Q_scSmooth_of`**: for all `a'`, `ε > 0`, `K`, `(b, w) ↦ Q_b w` is sc-smooth on
  `W ⊕ H^{3,δ₀}_c`.
* `gwIsoQRS_rev`: `Q_b` at the uniform parameters; **`gwIsoQRS_rev_scSmooth`**: it is
  sc-smooth on `W ⊕ H^{3,δ₀}_c`; **`gwIsoQRS_rev_w`**: `Q_b w(b, v) = v` for `b ∈ W` and
  `(b, v)` in the core; `gwIsoQRS_w_rev`: so `w(b, Q_b w) = w` on the image of the core.
* `gwIsoQRS_witness`: all hypotheses are satisfiable, and the core over `W` is not empty.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Comp51

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The family `Sh'` on the scale and the parameter `p'` -/

section Sh

variable (δs : ℕ → ℝ) (h0' : 0 ≤ δs 0) (hmono' : StrictMono δs)

local notation "ZZ" => Zs δs h0' hmono' 3

/-- **The family `Sh'_p` as sc-operators** of `E'_m = H^{3+m,δ'_m}(ℝ × S¹)`:
`u ↦ ρ_K(s) m_{R(p)}(s) (u ∘ ψ̄_p)`, `ψ_p = gwIsoQ_Psi L₀ 0 K 0 p`. -/
abbrev gwIsoQRS_ShSc (L₀ ε K : ℝ) (β : ℝ → ℝ) (p : ℝ × ℝ) : ScOperator ZZ ZZ :=
  c51_core 3 δs h0' hmono' (fun q => gwIsoQR_coef L₀ ε K β q.1 q.2)
    (fun q => gwIsoQ_Psi L₀ 0 K 0 q.1 q.2) p

/-- On level `m` it is the operator `gwIsoQR_ShH` of Stage 7 on `H^{3+m,δ'_m}`. -/
lemma gwIsoQRS_ShSc_apply (L₀ ε K : ℝ) (β : ℝ → ℝ) (p : ℝ × ℝ) (m : ℕ) (u : ZZ m) :
    gwIsoQRS_ShSc δs h0' hmono' L₀ ε K β p m u =
      gwIsoQR_ShH L₀ ε K K β (3 + m) (δ_nonneg δs h0' hmono' m) p u := rfl

/-- **`p ↦ Sh'_p` is in the class `IsScFam n` on `{p₁ > 0}`**, for every `n`. -/
theorem gwIsoQRS_ShSc_isScFam {L₀ ε : ℝ} (K : ℝ) {β : ℝ → ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hβ : IsCutoff β) (n : ℕ) :
    IsScFam n (ℝ × ℝ) ZZ ZZ gwIsoQ_B (gwIsoQRS_ShSc δs h0' hmono' L₀ ε K β) :=
  c51_isScFam 3 δs h0' hmono' n (gwIsoQR_c51Hyp (K := K) K hL₀ hε hβ)

/-- On `W`, `p'(b)` is given by the smooth formula in the shape `s = τ̃(b) - τ₀`. -/
lemma gwIsoQRS_pp_eq {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) {b : ℂ}
    (hb : b ∈ gwIsoPa_W a₀) :
    gwIsoQR_pp a₀ b =
      ((gwIsoT_P a₀).L ^ 2 / ((gwIsoT_P a₀).L + (gwIsoPa_shape a₀ b).re),
        (gwIsoT_P a₀).L * ((gwIsoT_P a₀).ϑ - ((gwIsoT_P a₀).ϑ + (gwIsoPa_shape a₀ b).im)) /
          ((gwIsoT_P a₀).L + (gwIsoPa_shape a₀ b).re)) := by
  have h4 := four_lt_glLength ha0 ha
  have hre := (abs_le.1 (Complex.abs_re_le_norm (gwIsoPa_shape a₀ b))).1
  have hL : (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L =
      (gwIsoT_P a₀).L + (gwIsoPa_shape a₀ b).re := by
    change max ((gwIsoT_P a₀).L + (gwIsoPa_shape a₀ b).re) 1 = _
    rw [gwIsoT_P_L ha0 ha]
    exact max_eq_left (by linarith [hb.2.2])
  simp only [gwIsoQR_pp, hL]
  rfl

/-- **`p'(b) = (L₀²/L_b, L₀(ϑ₀ - ϑ_b)/L_b)` is `C^∞` on `W`.** -/
lemma gwIsoQRS_pp_contDiffOn {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) :
    ContDiffOn ℝ ∞ (gwIsoQR_pp a₀) (gwIsoPa_W a₀) := by
  set L₀ := (gwIsoT_P a₀).L
  set ϑ₀ := (gwIsoT_P a₀).ϑ
  have hs : ContDiffOn ℝ ∞ (gwIsoPa_shape a₀) (gwIsoPa_W a₀) :=
    (gwIsoPa_shape_contDiffOn a₀).mono fun _ h => h.1
  have hre : ContDiffOn ℝ ∞ (fun b => (gwIsoPa_shape a₀ b).re) (gwIsoPa_W a₀) :=
    Complex.reCLM.contDiff.comp_contDiffOn hs
  have him : ContDiffOn ℝ ∞ (fun b => (gwIsoPa_shape a₀ b).im) (gwIsoPa_W a₀) :=
    Complex.imCLM.contDiff.comp_contDiffOn hs
  have hden : ContDiffOn ℝ ∞ (fun b => L₀ + (gwIsoPa_shape a₀ b).re) (gwIsoPa_W a₀) :=
    contDiffOn_const.add hre
  have hne : ∀ b ∈ gwIsoPa_W a₀, L₀ + (gwIsoPa_shape a₀ b).re ≠ 0 := fun b hb => by
    have h4 := four_lt_glLength ha0 ha
    have hr := (abs_le.1 (Complex.abs_re_le_norm (gwIsoPa_shape a₀ b))).1
    have : L₀ = glLength a₀ + 2 := gwIsoT_P_L ha0 ha
    linarith [hb.2.2]
  have h1 : ContDiffOn ℝ ∞ (fun b => L₀ ^ 2 / (L₀ + (gwIsoPa_shape a₀ b).re)) (gwIsoPa_W a₀) :=
    contDiffOn_const.div hden hne
  have h2 : ContDiffOn ℝ ∞ (fun b => L₀ * (ϑ₀ - (ϑ₀ + (gwIsoPa_shape a₀ b).im)) /
      (L₀ + (gwIsoPa_shape a₀ b).re)) (gwIsoPa_W a₀) :=
    (contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_const.add him))).div hden hne
  exact (h1.prodMk h2).congr fun b hb => gwIsoQRS_pp_eq ha0 ha hb

/-- **`b ↦ Sh'_{p'(b)}` is in the class `IsScFam n` on `W`**, for every `n`. -/
theorem gwIsoQRS_ShB_isScFam {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) {ε : ℝ} (K : ℝ)
    {β : ℝ → ℝ} (hε : 0 < ε) (hβ : IsCutoff β) (n : ℕ) :
    IsScFam n ℂ ZZ ZZ (gwIsoPa_W a₀)
      (fun b => gwIsoQRS_ShSc δs h0' hmono' (gwIsoT_P a₀).L ε K β (gwIsoQR_pp a₀ b)) :=
  gwIsoQ_isScFam_comp_contDiffOn
    (gwIsoQRS_ShSc_isScFam δs h0' hmono' K (gwIsoT_L_pos _) hε hβ n) (gwIsoPa_isOpen_W a₀)
    (gwIsoQRS_pp_contDiffOn ha0 ha) fun b _ => gwIsoQR_pp_mem_B a₀ b

end Sh

/-! ## 2. Tuples with the same values have the same representative -/

section RepCongr

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "nE" => Module.finrank ℝ E

/-- **The representative of a tuple depends only on its values almost everywhere**, whatever the
weights of the two tuples. -/
theorem gwIsoQRS_rep_congr {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} (h : Fin nE → H 3 hd)
    (h' : Fin nE → H 3 hd')
    (hae : ∀ k, (H.val (h k) : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (h' k)) :
    gwIsoQ_rep h = gwIsoQ_rep h' := by
  have hk : ∀ k, gwIsoQ_repH (inclH hd hd (by norm_num : 2 ≤ 3) le_rfl (h k)) =
      gwIsoQ_repH (inclH hd' hd' (by norm_num : 2 ≤ 3) le_rfl (h' k)) := fun k => by
    set u' := inclH hd' hd' (by norm_num : 2 ≤ 3) le_rfl (h' k)
    have e : (H.val u' : ℝ × ℝ → ℝ) = H.val (h' k) := rfl
    have e' : (H.val (inclH hd hd (by norm_num : 2 ≤ 3) le_rfl (h k)) : ℝ × ℝ → ℝ) =
        H.val (h k) := rfl
    have hae' : (H.val (inclH hd hd (by norm_num : 2 ≤ 3) le_rfl (h k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        gwIsoQ_repH u' := by
      rw [e']
      refine (hae k).trans ?_
      rw [← e]
      exact gwIsoQ_repH_ae u'
    funext x
    exact gwIsoQ_repH_eqOn _ isOpen_univ (gwIsoQ_repH_continuous u').continuousOn
      (fun s _ t => gwIsoQ_repH_per u' s t) hae' ⟨mem_univ x.1, mem_univ x.2⟩
  funext ζ
  simp only [gwIsoQ_rep, hk]

end RepCongr

/-! ## 3. The family `b ↦ ∑_k Out_{a',k} ∘ Sh'_{p'(b)} ∘ In'_k + V ∘ ev_{e₂}` -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)
  {a' : ℂ} (ha0' : a' ≠ 0) (ha1' : ‖a'‖ < gwIsoKP_a1 A hF)
  (δs : ℕ → ℝ) (h0' : 0 ≤ δs 0) (hmono' : StrictMono δs)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ZZ" => Zs δs h0' hmono' 3
local notation "nE" => Module.finrank ℝ E
local notation "hd'" => δ_nonneg δs h0' hmono' 0
local notation "WW" => gwIsoPa_W a₀
local notation "ha" => gwIsoKP_a1_half hF ha1

/-- The coordinate `k` of the family: `Out_{a',k} ∘ Sh'_{p'(b)} ∘ In'_k`. -/
def gwIsoQRS_term (ε K : ℝ) (k : Fin nE) (b : ℂ) : ScOperator SE SE :=
  (gwIsoQOS_OutSc hD hS hF hβ ha0' ha1' δs h0' hmono' k).comp
    ((gwIsoQRS_ShSc δs h0' hmono' (gwIsoT_P a₀).L ε K β (gwIsoQR_pp a₀ b)).comp
      (gwIsoQRS_InSc hD hS ha0 (ha) hβ δs h0' hmono' (gwIsoT_P a₀).L k))

/-- **The family `b ↦ ∑_k Out_{a',k} ∘ Sh'_{p'(b)} ∘ In'_k + V ∘ ev_{e₂}`** of sc-operators of
`H^{3,δ₀}_c`. -/
def gwIsoQRS_fam (ε K : ℝ) (b : ℂ) : ScOperator SE SE :=
  gwIsoQW_sumOp nE (fun k => gwIsoQRS_term hD hS hF hβ ha0 ha1 ha0' ha1' δs h0' hmono' ε K k b) +
    gwIsoQRS_CstSc hD hS hF hβ ha0 ha1

/-- **The family is in the class `IsScFam n` on `W`**, for every `n`, `ε > 0` and `K`. -/
theorem gwIsoQRS_fam_isScFam {ε : ℝ} (hε : 0 < ε) (K : ℝ) (n : ℕ) :
    IsScFam n ℂ SE SE WW (gwIsoQRS_fam hD hS hF hβ ha0 ha1 ha0' ha1' δs h0' hmono' ε K) :=
  (gwIsoQW_isScFam_sum n nE fun k =>
    (gwIsoQRS_ShB_isScFam δs h0' hmono' ha0 (ha) K hε hβ n).sandwich
      (gwIsoQOS_OutSc hD hS hF hβ ha0' ha1' δs h0' hmono' k)
      (gwIsoQRS_InSc hD hS ha0 (ha) hβ δs h0' hmono' (gwIsoT_P a₀).L k)).add
    (isScFam_const n WW (gwIsoQRS_CstSc hD hS hF hβ ha0 ha1))

/-- **The tuple of the family has the values of the tuple of Stage 7**:
`Sh'_{p'(b)} (In'_k w)` at the weight `δ'_0` and at the weight `0` agree almost everywhere. -/
theorem gwIsoQRS_tup_ae {ε : ℝ} (hε : 0 < ε) (K : ℝ) (b : ℂ) (w : SE 0) (k : Fin nE) :
    (H.val (gwIsoQRS_ShSc δs h0' hmono' (gwIsoT_P a₀).L ε K β (gwIsoQR_pp a₀ b) 0
        (gwIsoQRS_InSc hD hS ha0 (ha) hβ δs h0' hmono' (gwIsoT_P a₀).L k 0 w)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      H.val (gwIsoQR_tup hD hS hF hβ ha0 ha1 ε K b w k) := by
  have hL : 0 < (gwIsoT_P a₀).L := gwIsoT_L_pos _
  have hp := gwIsoQR_pp_mem_B a₀ b
  have e1 := gwIsoQR_ShH_ae K K 3 hd' hL hε hβ hp
    (gwIsoQRS_InSc hD hS ha0 (ha) hβ δs h0' hmono' (gwIsoT_P a₀).L k 0 w)
  have e2 := gwIsoQR_comp_ae K hL hε hβ hp
    (gwIsoQRS_InSc_zero_ae hD hS ha0 (ha) hβ δs h0' hmono' (gwIsoT_P a₀).L k w)
  have e3 := gwIsoQR_ShH_ae K K 3 (le_refl (0 : ℝ)) hL hε hβ hp
    (gwIsoQR_In hD hS ha0 (ha) hβ (gwIsoT_P a₀).L (le_refl (0 : ℝ)) w k)
  have e4 := gwIsoQR_comp_ae K hL hε hβ hp
    (gwIsoQR_In_ae hD hS ha0 (ha) hβ (gwIsoT_P a₀).L (le_refl (0 : ℝ)) w k)
  filter_upwards [e1, e2, e3, e4] with x h1 h2 h3 h4
  exact h1.trans (Eq.trans (congrArg _ (h2.trans h4.symm)) h3.symm)

/-- **The splicing at `a'` does not see the weight**: `Out_{a'}` of the tuple of the family is
`Out_{a'}` of the tuple of Stage 7. -/
theorem gwIsoQRS_Out_tup {ε : ℝ} (hε : 0 < ε) (K : ℝ) (b : ℂ) (w : SE 0) :
    gwIsoQ_Out hD hS hF hβ ha0' ha1' hd' (fun k =>
        gwIsoQRS_ShSc δs h0' hmono' (gwIsoT_P a₀).L ε K β (gwIsoQR_pp a₀ b) 0
          (gwIsoQRS_InSc hD hS ha0 (ha) hβ δs h0' hmono' (gwIsoT_P a₀).L k 0 w)) =
      gwIsoQ_Out hD hS hF hβ ha0' ha1' (le_refl (0 : ℝ))
        (gwIsoQR_tup hD hS hF hβ ha0 ha1 ε K b w) := by
  set hT : Fin nE → H 3 hd' := fun k =>
    gwIsoQRS_ShSc δs h0' hmono' (gwIsoT_P a₀).L ε K β (gwIsoQR_pp a₀ b) 0
      (gwIsoQRS_InSc hD hS ha0 (ha) hβ δs h0' hmono' (gwIsoT_P a₀).L k 0 w) with hTdef
  have hrep : gwIsoQ_rep hT = gwIsoQ_rep (gwIsoQR_tup hD hS hF hβ ha0 ha1 ε K b w) :=
    gwIsoQRS_rep_congr _ _ (gwIsoQRS_tup_ae hD hS hF hβ ha0 ha1 δs h0' hmono' hε K b w)
  refine gwIsoU_eta_inj hD ?_
  rw [gwIsoQ_Out_eta, gwIsoQ_Out_eta, gwIsoQ_Out_cst_eq, gwIsoQ_Out_cst_eq, hrep]

/-- **Level `0` of the family is the reverse preimage operator `Q_b` of Stage 7**, for every
`b`. -/
theorem gwIsoQRS_fam_zero {ε : ℝ} (hε : 0 < ε) (K : ℝ) (b : ℂ) (w : SE 0) :
    gwIsoQRS_fam hD hS hF hβ ha0 ha1 ha0' ha1' δs h0' hmono' ε K b 0 w =
      gwIsoQR_Q hD hS hF hβ ha0 ha1 ha0' ha1' ε K b w := by
  rw [gwIsoQRS_fam, ScOperator.add_apply, gwIsoQW_sumOp_apply, gwIsoQRS_CstSc_zero,
    gwIsoQR_Q_apply, ← gwIsoQRS_Out_tup hD hS hF hβ ha0 ha1 ha0' ha1' δs h0' hmono' hε K b w]
  congr 1
  refine (Finset.sum_congr rfl fun k _ => ?_).trans
    (ContinuousLinearMap.sum_comp_single _ _ (gwIsoQ_Out hD hS hF hβ ha0' ha1' hd') _)
  rw [gwIsoQRS_term, ScOperator.comp_apply, ScOperator.comp_apply, gwIsoQOS_OutSc_zero]
  rfl

include δs h0' hmono' in
/-- **`(b, w) ↦ Q_b w` is sc-smooth on `W ⊕ H^{3,δ₀}_c`**, for every auxiliary parameter `a'`,
every `ε > 0` and every `K`. -/
theorem gwIsoQRS_Q_scSmooth_of {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := SE) (famDom SE WW)
      (fun p => gwIsoQR_Q hD hS hF hβ ha0 ha1 ha0' ha1' ε K p.1 p.2) := by
  have e : (fun p : ((ScBanach.const ℂ).prod SE) 0 =>
      gwIsoQR_Q hD hS hF hβ ha0 ha1 ha0' ha1' ε K p.1 p.2) =
      famMap (gwIsoQRS_fam hD hS hF hβ ha0 ha1 ha0' ha1' δs h0' hmono' ε K) :=
    funext fun p => (gwIsoQRS_fam_zero hD hS hF hβ ha0 ha1 ha0' ha1' δs h0' hmono' hε K
      p.1 p.2).symm
  rw [e]
  exact fun n => (gwIsoQRS_fam_isScFam hD hS hF hβ ha0 ha1 ha0' ha1' δs h0' hmono' hε K
    n).isSck (gwIsoPa_isOpen_W a₀)

end Fam

/-! ## 4. The reverse transition at uniform parameters -/

section Rev

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "WW" => gwIsoPa_W a₀
local notation "ww" => gwIsoPb_w S j hD hF hβ ha0 ha1
local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)

/-- **An auxiliary parameter** `a'` with `0 < |a'| < a₁` and `R_{a'} ≥ R_{a₀} + 5`. -/
def gwIsoQRS_far (hF : gwIsoKI_Far A) (a₀ : ℂ) : ℂ :=
  (gwIsoQR_exists_far (gwIsoKP_a1_pos hF) (glLength a₀ + 5)).choose

lemma gwIsoQRS_far_spec (hF : gwIsoKI_Far A) (a₀ : ℂ) :
    gwIsoQRS_far hF a₀ ≠ 0 ∧ ‖gwIsoQRS_far hF a₀‖ < gwIsoKP_a1 A hF ∧
      glLength a₀ + 5 ≤ glLength (gwIsoQRS_far hF a₀) :=
  (gwIsoQR_exists_far (gwIsoKP_a1_pos hF) (glLength a₀ + 5)).choose_spec

/-- **The reverse transition** `(b, w) ↦ Q_b w`, with the parameters `a' = gwIsoQRS_far`,
`ε = L₀/4` and `K = R_{a₀}/2 + 3`, which serve at every point of `W`. -/
def gwIsoQRS_rev : ((ScBanach.const ℂ).prod SE) 0 → SE 0 := fun p =>
  gwIsoQR_Q hD hS hF hβ ha0 ha1 (gwIsoQRS_far_spec hF a₀).1 (gwIsoQRS_far_spec hF a₀).2.1
    ((gwIsoT_P a₀).L / 4) (glLength a₀ / 2 + 3) p.1 p.2

/-- **The reverse transition `(b, w) ↦ Q_b w` is sc-smooth on `W ⊕ H^{3,δ₀}_c`.** -/
theorem gwIsoQRS_rev_scSmooth :
    IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := SE) (famDom SE WW)
      (gwIsoQRS_rev hD hS hF hβ ha0 ha1) :=
  gwIsoQRS_Q_scSmooth_of hD hS hF hβ ha0 ha1 (gwIsoQRS_far_spec hF a₀).1
    (gwIsoQRS_far_spec hF a₀).2.1 δ h0 hmono (by positivity [gwIsoT_L_pos (gwIsoT_P a₀)]) _

include hδ0 in
/-- **On the image of the core, the reverse transition inverts `w(b, ·)`**: `Q_b w(b, v) = v`
for every `b ∈ W` and every `(b, v)` in the core. -/
theorem gwIsoQRS_rev_w {b : ℂ} (hbW : b ∈ WW) {v : SE 0} (hv : (b, v) ∈ KK) :
    gwIsoQRS_rev hD hS hF hβ ha0 ha1 (b, ww (b, v)) = v := by
  obtain ⟨ha0', ha1', hR'⟩ := gwIsoQRS_far_spec hF a₀
  have ha := gwIsoKP_a1_half hF ha1
  have h4 := four_lt_glLength ha0 ha
  have hP : (gwIsoT_P a₀).L = glLength a₀ + 2 := gwIsoT_P_L ha0 ha
  have hQL : (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L = glLength b + 2 := by
    rw [gwIsoO_P_L ha0 ha hbW.2.2, gwIsoPa_shape_re]; ring
  have hre := abs_le.1 ((Complex.abs_re_le_norm (gwIsoPa_shape a₀ b)).trans hbW.2.2.le)
  rw [gwIsoPa_shape_re] at hre
  have hb4 := four_lt_glLength (gwIsoPa_W_ne hbW) hbW.2.1
  have hpp : 2 * ((gwIsoT_P a₀).L / 4) ≤ (gwIsoQR_pp a₀ b).1 := by
    change 2 * ((gwIsoT_P a₀).L / 4) ≤
      (gwIsoT_P a₀).L ^ 2 / (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L
    rw [hQL, hP, le_div_iff₀ (by linarith)]
    nlinarith [hre.1, hre.2]
  exact gwIsoQR_Q_pre S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1'
    (by positivity [gwIsoT_L_pos (gwIsoT_P a₀)]) hbW hpp (by linarith [hre.2])
    (by linarith [hre.2]) hv

include hδ0 in
/-- **`w(b, Q_b w) = w` on the image of the core**: for `b ∈ W`, `(b, v)` in the core and
`w = w(b, v)`. -/
theorem gwIsoQRS_w_rev {b : ℂ} (hbW : b ∈ WW) {v : SE 0} (hv : (b, v) ∈ KK) :
    ww (b, gwIsoQRS_rev hD hS hF hβ ha0 ha1 (b, ww (b, v))) = ww (b, v) := by
  rw [gwIsoQRS_rev_w S j hD hS hF hδ0 hβ ha0 ha1 hbW hv]

end Rev

/-! ## 5. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **All hypotheses are satisfiable**: for the data of `gwIsoMix_witness` and the cut-off
`stdCutoff`, `W` contains `a₀`, the core contains `(a₀, 0)`, the reverse transition is sc-smooth
on `W ⊕ H^{3,δ₀}_c`, and it inverts `w(b, ·)` on the core over `W`. -/
theorem gwIsoQRS_witness :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      a₀ ∈ gwIsoPa_W a₀ ∧
      ((a₀, 0) : ℂ × sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD 0) ∈
        ScSplicing.core (gwIsoLS_splicing S j isCutoff_stdCutoff hF hD nodeWeights_spec.1) ∧
      IsScSmooth (E := (ScBanach.const ℂ).prod
          (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD))
        (F := sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD)
        (famDom (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD)
          (gwIsoPa_W a₀)) (gwIsoQRS_rev hD hS hF isCutoff_stdCutoff ha0 ha1) ∧
      ∀ b ∈ gwIsoPa_W a₀,
        ∀ v : sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD 0,
        (b, v) ∈ ScSplicing.core (gwIsoLS_splicing S j isCutoff_stdCutoff hF hD
          nodeWeights_spec.1) →
        gwIsoQRS_rev hD hS hF isCutoff_stdCutoff ha0 ha1
          (b, gwIsoPb_w S j hD hF isCutoff_stdCutoff ha0 ha1 (b, v)) = v := by
  obtain ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, -⟩ := gwIsoMix_witness (E := E)
  have hδ0 := nodeWeights_spec.1
  have hβ := isCutoff_stdCutoff
  refine ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, gwIsoPa_mem_W ha0 (gwIsoKP_a1_half hF ha1),
    ⟨show ‖a₀‖ < gwIsoKP_a1 A hF from ha1, map_zero _⟩,
    gwIsoQRS_rev_scSmooth hD hS hF hβ ha0 ha1,
    fun b hb v hv => gwIsoQRS_rev_w S j hD hS hF hδ0 hβ ha0 ha1 hb hv⟩

end Witness

end GWMemoir
