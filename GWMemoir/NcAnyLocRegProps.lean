import GWMemoir.NcAnyLocReg
import GWMemoir.NcAnyLocEmbed
import GWMemoir.NcAnyRegProps

/-!
# The regularizing clause of Proposition 4.7 near the diagonal

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
for the section `f_u(η) = C(u + η, u) ∂̄_J(u + η)` of `GWMemoir.NcAnyLocMap`, on the ball
`‖η‖ < r`, `r = ε / (K + 1)` (`NcLocData.rad`), where `‖η(y)‖ < ε` for all `y`
(`GWMemoir.norm_lt_of_mem_ball`) and so `C(u + η, u) = Γ(u + η, u)⁻¹`.

With `w = u + η`, pointwise `P(w) ∂̄_J(w) = (1 + N(w, u)) f_u(η)`, where
`N(w, u) = P(w) Γ(w, u) − 1` (`uW_eq_chain`, using `Γ C = 1` near the diagonal).  If `f_u(η)` is
of class `(3+m, δ_{m+1})` for `η` of class `(3+m, δ_m)`, so is `P(w) ∂̄_J(w)`, by the product
`ncAny_mulUp` of `GWMemoir.NcAnyRegProps`.  Since `P(w) ∂̄_J(w) = L_w w` for the frozen operator
`L` of `GWMemoir.NcAnyLocReg`, its regularity (`NcLocData.frozenAt`) gives `w`, hence `η`, of
class `(4+m, δ_{m+1})`.

## Main results

* **`regularizing_uF`**: the regularizing clause on the ball;
* **`prop_4_7_uF`**: Proposition 4.7 in memoir form for `f_u` on the ball.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcLocData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcLocData E)

/-- The radius `r = ε / (K + 1)` of the ball on which the section is the memoir's. -/
def rad : ℝ := D.eps / (ncLocK E + 1)

lemma rad_pos : 0 < D.rad :=
  div_pos D.eps_pos (by linarith [ncLocK_nonneg (E := E)])

/-! ## 1. `P(w) ∂̄_J(w)` from `f_u(η)` -/

/-- `N(w, u) = P(w) Γ(w, u) − 1`. -/
def Nc (w u : E) : E →L[ℝ] E := D.P w ∘L gammaFlat D.acs w u - ContinuousLinearMap.id ℝ E

lemma contDiff_Nc : ContDiff ℝ ∞ (Function.uncurry D.Nc) :=
  ((D.contDiff_P.comp contDiff_fst).clm_comp (contDiff_gammaFlat D.acs)).sub contDiff_const

lemma Nc_zero : D.Nc 0 0 = 0 := by
  rw [Nc, P_zero, gammaFlat_self, ContinuousLinearMap.id_comp, sub_self]

section Chain

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- **`(1 + N(w, u)) z` on level `0`**, `w = v + p_u`. -/
def chain0 (v : (blocks A δ h0 hmono) 0) (z : (fibreBlocks A δ h0 hmono) 0) :
    (fibreBlocks A δ h0 hmono) 0 :=
  z + ncAny_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_Nc D.Nc_zero 0
    (v + NcJData.Pu δ h0 hmono hus 0) (NcJData.Pu δ h0 hmono hus 0) z

/-- **`(1 + N(w, u)) z` for `v` of level `n` and `z` of level `n + 1`.** -/
def chainN (n : ℕ) (v : (blocks A δ h0 hmono) n) (z : (fibreBlocks A δ h0 hmono) (n + 1)) :
    (fibreBlocks A δ h0 hmono) (n + 1) :=
  z + ncAny_mulUp G δ h0 hmono D.contDiff_Nc D.Nc_zero n
    (v + NcJData.Pu δ h0 hmono hus n) (NcJData.Pu δ h0 hmono hus n) z

lemma toBase_chainN (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (z : (fibreBlocks A δ h0 hmono) (n + 1)) :
    (fibreBlocks A δ h0 hmono).toBase (n + 1) (D.chainN G δ h0 hmono hus n v z) =
      D.chain0 G δ h0 hmono hus ((blocks A δ h0 hmono).toBase n v)
        ((fibreBlocks A δ h0 hmono).toBase (n + 1) z) := by
  rw [chainN, chain0, map_add, ncAny_toBase_mulUp, map_add, NcJData.toBase_Pu,
    NcJData.Pu_zero]

/-- **`P(w) ∂̄_J(w) = (1 + N(w, u)) f_u(η)` on the blocks of level `0`**, `w = u + η`, `η` in the
ball: the frozen operator at `w` applied to `w` is the chain applied to `f_u(η)`. -/
theorem uW_eq_chain {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    (hsm : ‖v‖ < D.rad) :
    D.chain0 G δ h0 hmono hus v (D.uFL G δ h0 hmono hus 0 v) =
      D.regL G δ h0 hmono 0 (v + NcJData.Pu δ h0 hmono hus 0)
        (v + NcJData.Pu δ h0 hmono hus 0) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  obtain ⟨η, hc, hr⟩ := NcJData.ncJ_rep_of_mem δ h0 hmono hv
  have hη : ∀ y, ‖η y‖ < D.eps := fun y =>
    norm_lt_of_mem_ball (x := ⟨v, hv⟩) hsm hc hr y
  have hru : IsRep u (NcJData.Pu (A := A) δ h0 hmono hus 0) := by
    rw [NcJData.Pu_zero]; exact isRep_smoothBlocks A δ h0 hmono hus
  have hr' : IsRep (η + u) (v + NcJData.Pu δ h0 hmono hus 0) := hr.add hru
  have hf := D.isFormRep_uFL G δ h0 hmono hus hc hr
  have h1 := hf.add (ncAny_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_Nc
      D.Nc_zero hnn (fun _ => rfl) hr' hru hf)
  have hW := D.isFormRep_regL G δ h0 hmono (NcJData.ncJ_isContSection_add hus hc) hr' hr'
  refine h1.unique (NcJData.ncJ_rep_congr hW (funext fun y => ?_))
  ext1 e
  simp only [Pi.add_apply, add_apply, ContinuousLinearMap.comp_apply, Nc, sub_apply,
    ContinuousLinearMap.id_apply, Fu_apply]
  rw [add_comm u η, add_comm (u y) (η y),
    D.gam_C_apply (by rw [add_sub_cancel_right]; exact hη y)]
  simp only [dbarVar, NodalSurface.dbar, NcJData.tu_eq_dForm, Pi.add_apply]
  abel

end Chain

/-! ## 2. The regularizing clause -/

section Reg

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- **The regularizing clause of Proposition 4.7 for `f_u` on the ball**: if `‖η‖ < r` and
`f_u(η)` is of class `(3+m, δ_{m+1})` for `η` of class `(3+m, δ_m)`, then `η` is of class
`(4+m, δ_{m+1})`. -/
theorem regularizing_uF (m : ℕ) (x : (secSc A δ h0 hmono) m)
    (hxU : ‖(secSc A δ h0 hmono).toBase m x‖ < D.rad)
    (hfx : D.uF G δ h0 hmono hus ((secSc A δ h0 hmono).toBase m x) ∈
      range ((D.fibScU hus A δ h0 hmono).toBase (m + 1))) :
    (secSc A δ h0 hmono).toBase m x ∈ range ((secSc A δ h0 hmono).toBase (m + 1)) := by
  obtain ⟨z, hz⟩ := hfx
  set v0 := (blocks A δ h0 hmono).toBase m x.1 with hv0
  have hv0mem : v0 ∈ sectionSpace A δ h0 hmono := by
    rw [hv0, ← secSc_coe_toBase]; exact ((secSc A δ h0 hmono).toBase m x).2
  have hv0sm : ‖v0‖ < D.rad := by
    rw [hv0, ← secSc_coe_toBase]; exact hxU
  have hz1 : (fibreBlocks A δ h0 hmono).toBase (m + 1) z.1 = D.uFL G δ h0 hmono hus 0 v0 := by
    have := congrArg Subtype.val hz
    rw [D.fibScU_coe_toBase] at this
    rw [this, hv0, ← secSc_coe_toBase]
    rfl
  set p : (secSc A δ h0 hmono) m := x + ncJ_ptL δ h0 hmono hus m
  have hp : (blocks A δ h0 hmono).toBase m p.1 = v0 + NcJData.Pu δ h0 hmono hus 0 := by
    change (blocks A δ h0 hmono).toBase m (x.1 + NcJData.Pu δ h0 hmono hus m) = _
    rw [map_add, NcJData.toBase_Pu, NcJData.Pu_zero]
  have hW : (fibreBlocks A δ h0 hmono).toBase m (D.regL G δ h0 hmono m p.1 p.1) =
      (fibreBlocks A δ h0 hmono).toBase (m + 1) (D.chainN G δ h0 hmono hus m x.1 z.1) := by
    rw [D.toBase_chainN, hz1, D.uW_eq_chain G δ h0 hmono hus hv0mem hv0sm, D.toBase_regL, hp]
  obtain ⟨q, hq⟩ := D.frozenAt G δ h0 hmono m p p ⟨_, hW.symm⟩
  refine ⟨q - ncJ_ptL δ h0 hmono hus (m + 1), ?_⟩
  rw [map_sub, hq, NcJData.ncJ_toBase_ptL_succ, map_add, add_sub_cancel_right]

/-- **Memoir Proposition 4.7, p. 102, in full memoir form, on the ball `‖η‖ < r`**: the section
`f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` of `sphere3`, `Q = E`, at a smooth centre `u`, from the ball
of `H^{3,δ₀}_c(S², u*TQ)` to the fibre at `u`, is sc-smooth and regularizing. -/
theorem prop_4_7_uF :
    Prop_4_7 (Metric.ball 0 D.rad) (D.uF G δ h0 hmono hus) :=
  ⟨(D.isScSmooth_uF G δ h0 hmono hus).of_subset
      (relOpen_of_isOpen Metric.isOpen_ball).isScDomain (subset_univ _),
    fun m x hx hfx => D.regularizing_uF G δ h0 hmono hus m x
      (by simpa [ScBanach.mem_lvlSet, Metric.mem_ball, dist_zero_right] using hx) hfx⟩

end Reg

end NcLocData

end GWMemoir
