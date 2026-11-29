import GWMemoir.NcAnyReg
import GWMemoir.NcAnyWitness

/-!
# Proposition 4.7 at an arbitrary smooth almost complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
for the section `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` of `GWMemoir.NcAnyMap` (`J` an arbitrary
smooth almost complex structure on `E` with `Γ(w, u)` invertible for all `w, u`).

With `w = u + η`, pointwise `C(w, 0) ∂̄_J(w) = (1 + N(w, u)) f_u(η)`, where
`N(w, u) = C(w, 0) Γ(w, u) − 1` (`uW_eq_chain`). If `f_u(η)` is of class `(3+m, δ_{m+1})` for `η` of
class `(3+m, δ_m)`, so is `C(w, 0) ∂̄_J(w)`: the coefficient `N(w, u)` is a composition of the
coordinates of `w` and `u`, of class `(3+m, δ_m)`, and the product
`H^{3+m,δ_m} · H^{3+m,δ_{m+1}} ⊂ H^{3+m,δ_{m+1}}` holds (`ncAny_mulUp`). Since
`C(w, 0) ∂̄_J(w) = L_w w` for the frozen operator `L` of `GWMemoir.NcAnyReg`, its regularity
(`NcAnyData.frozenAt`) gives `w`, hence `η`, of class `(4+m, δ_{m+1})`.

## Main results

* **`regularizing_uF`**: the regularizing clause;
* **`prop_4_7_uF`**, **`prop_4_7_uFu`**: Proposition 4.7 in full memoir form for `f_u`, on the
  sc-spaces at `0` and at `u`;
* **`ncAny_witness_4_7`**: the witness of `GWMemoir.NcAnyWitness` (outside the class `NcJData`)
  with Propositions 4.7, 4.23, 4.25 and 4.8.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. A coefficient of level `n` times a form of level `n + 1` -/

section MulUp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {M : E → E → E →L[ℝ] E} (hM : ContDiff ℝ ∞ (Function.uncurry M)) (hM0 : M 0 0 = 0)

/-- The block `o = (i, d, k)` of `w ↦ M(η₁, η₂) w`, `η₁, η₂` of level `n`, `w` of level
`n + 1`. -/
def ncAny_mulUpBlock (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) (o : Ix A) :
    (fibreBlocks A δ h0 hmono) (n + 1) →L[ℝ] H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  ∑ k', (NcJData.mulUpL δ h0 hmono n
      (ncAny_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k')).comp
    ((ContinuousLinearMap.proj (o.1, o.2.1, k')).comp (ContinuousLinearMap.fst ℝ _ _))

/-- **Multiplication of a form of level `n + 1` by `M(η₁, η₂)`, `η₁, η₂` of level `n`.** -/
def ncAny_mulUp (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono) (n + 1) →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1) :=
  (ContinuousLinearMap.pi fun o => ncAny_mulUpBlock G δ h0 hmono hM hM0 n v₁ v₂ o).prod 0

lemma ncAny_coeFn_mulUp (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) (n + 1)) (o : Ix A) :
    (H.val ((ncAny_mulUp G δ h0 hmono hM hM0 n v₁ v₂ w).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ k', ncAny_g M o.2.2 k'
        (Sum.elim (fun l => H.val (ncBlock_recL sphere3_chartsOnto G δ h0 hmono n (o.1, l) v₁) x)
          (fun l => H.val (ncBlock_recL sphere3_chartsOnto G δ h0 hmono n (o.1, l) v₂) x)) *
          H.val (w.1 (o.1, o.2.1, k')) x := by
  have e0 : (ncAny_mulUp G δ h0 hmono hM hM0 n v₁ v₂ w).1 o = ∑ k', NcJData.mulUpL δ h0 hmono n
      (ncAny_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k')
        (w.1 (o.1, o.2.1, k')) := by
    change ncAny_mulUpBlock G δ h0 hmono hM hM0 n v₁ v₂ o w = _
    rw [ncAny_mulUpBlock, _root_.sum_apply]
    rfl
  rw [e0]
  have e : H.val (∑ k', NcJData.mulUpL δ h0 hmono n
      (ncAny_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k')
        (w.1 (o.1, o.2.1, k'))) =
      ∑ k', H.val (NcJData.mulUpL δ h0 hmono n
        (ncAny_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k')
          (w.1 (o.1, o.2.1, k'))) :=
    map_sum (valCLM (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))) _ _
  rw [e]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun k' => H.val
      (NcJData.mulUpL δ h0 hmono n
        (ncAny_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k')
          (w.1 (o.1, o.2.1, k'))),
    ae_all_iff.2 fun k' => NcJData.val_mulUpL δ h0 hmono n
      (ncAny_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k')
        (w.1 (o.1, o.2.1, k')),
    ae_all_iff.2 fun k' => NcAny.val_compHV (by omega : 3 ≤ 3 + n)
      (Neck.δ_nonneg δ h0 hmono n) (contDiff_ncAny_g hM o.2.2 k') (ncAny_g_zero hM0 o.2.2 k')
      (ncAny_tup sphere3_chartsOnto G δ h0 hmono n v₁ v₂ o.1)] with x h1 h2 h3
  rw [h1]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [h2 k', ncAny_coefH, h3 k', ncAny_val_tup]

/-- **On level `0` the product is `ncAny_mulFormL`.** -/
lemma ncAny_toBase_mulUp (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) (n + 1)) :
    (fibreBlocks A δ h0 hmono).toBase (n + 1) (ncAny_mulUp G δ h0 hmono hM hM0 n v₁ v₂ w) =
      ncAny_mulFormL sphere3_chartsOnto G δ h0 hmono hM hM0 0
        ((blocks A δ h0 hmono).toBase n v₁) ((blocks A δ h0 hmono).toBase n v₂)
        ((fibreBlocks A δ h0 hmono).toBase (n + 1) w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_fibre_toBase (n + 1) _ o).trans (Lp.ext ?_)
  filter_upwards [ncAny_coeFn_mulUp G δ h0 hmono hM hM0 n v₁ v₂ w o,
    ncAny_coeFn_mulFormL sphere3_chartsOnto G δ h0 hmono hM hM0 0
      ((blocks A δ h0 hmono).toBase n v₁) ((blocks A δ h0 hmono).toBase n v₂)
      ((fibreBlocks A δ h0 hmono).toBase (n + 1) w) o]
    with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  simp only [ncBlock_val_recL_toBase sphere3_chartsOnto G δ h0 hmono n]
  exact Finset.sum_congr rfl fun k' _ => by rw [val_fibre_toBase]

end MulUp

namespace NcAnyData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcAnyData E)

/-! ## 2. `C(w, 0) ∂̄_J(w)` from `f_u(η)` -/

/-- `N(w, u) = C(w, 0) Γ(w, u) − 1`. -/
def Nc (w u : E) : E →L[ℝ] E := D.C w 0 ∘L gammaFlat D.acs w u - ContinuousLinearMap.id ℝ E

lemma contDiff_Nc : ContDiff ℝ ∞ (Function.uncurry D.Nc) :=
  ((D.contDiff_C_comp contDiff_fst (contDiff_const (c := (0 : E)))).clm_comp
    (contDiff_gammaFlat D.acs)).sub contDiff_const

lemma Nc_zero : D.Nc 0 0 = 0 := by
  rw [Nc, C_self, gammaFlat_self, ContinuousLinearMap.id_comp, sub_self]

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

/-- **`C(w, 0) ∂̄_J(w) = (1 + N(w, u)) f_u(η)` on the blocks of level `0`**, `w = u + η`: the
frozen operator at `w` applied to `w` is the chain applied to `f_u(η)`. -/
theorem uW_eq_chain {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    D.chain0 G δ h0 hmono hus v (D.uFL G δ h0 hmono hus 0 v) =
      D.regL G δ h0 hmono 0 (v + NcJData.Pu δ h0 hmono hus 0)
        (v + NcJData.Pu δ h0 hmono hus 0) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  obtain ⟨η, hc, hr⟩ := NcJData.ncJ_rep_of_mem δ h0 hmono hv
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
  rw [add_comm u η, add_comm (u y) (η y), gam_C_apply]
  simp only [dbarVar, NodalSurface.dbar, NcJData.tu_eq_dForm, Pi.add_apply]
  abel

end Chain

/-! ## 3. The regularizing clause -/

section Reg

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- **The regularizing clause of Proposition 4.7 for `f_u`**: if `f_u(η)` is of class
`(3+m, δ_{m+1})` for `η` of class `(3+m, δ_m)`, then `η` is of class `(4+m, δ_{m+1})`. -/
theorem regularizing_uF (m : ℕ) (x : (secSc A δ h0 hmono) m)
    (hfx : D.uF G δ h0 hmono hus ((secSc A δ h0 hmono).toBase m x) ∈
      range ((D.fibScU hus A δ h0 hmono).toBase (m + 1))) :
    (secSc A δ h0 hmono).toBase m x ∈ range ((secSc A δ h0 hmono).toBase (m + 1)) := by
  obtain ⟨z, hz⟩ := hfx
  set v0 := (blocks A δ h0 hmono).toBase m x.1 with hv0
  have hv0mem : v0 ∈ sectionSpace A δ h0 hmono := by
    rw [hv0, ← secSc_coe_toBase]; exact ((secSc A δ h0 hmono).toBase m x).2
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
    rw [D.toBase_chainN, hz1, D.uW_eq_chain G δ h0 hmono hus hv0mem, D.toBase_regL, hp]
  obtain ⟨q, hq⟩ := D.frozenAt G δ h0 hmono m p p ⟨_, hW.symm⟩
  refine ⟨q - ncJ_ptL δ h0 hmono hus (m + 1), ?_⟩
  rw [map_sub, hq, NcJData.ncJ_toBase_ptL_succ, map_add, add_sub_cancel_right]

/-- **Memoir Proposition 4.7, p. 102, in full memoir form, at an arbitrary smooth centre `u`,
for an arbitrary smooth `J` with `Γ` invertible**: the section `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)`
of `sphere3`, `Q = E`, from `H^{3,δ₀}_c(S², u*TQ)` to the fibre at `u`, is sc-smooth and
regularizing. -/
theorem prop_4_7_uF : Prop_4_7 univ (D.uF G δ h0 hmono hus) :=
  ⟨D.isScSmooth_uF G δ h0 hmono hus, fun m x _ hfx => D.regularizing_uF G δ h0 hmono hus m x hfx⟩

/-- **Memoir Proposition 4.7, p. 102, at the centre `u`**, on the sc-spaces at `u`. -/
theorem prop_4_7_uFu : Prop_4_7 univ (D.uFu G δ h0 hmono hus) :=
  (ncMap_transport (ncJ_secSc_eq u A δ h0 hmono).symm rfl
    (D.uFu_heq G δ h0 hmono hus).symm).1 (D.prop_4_7_uF G δ h0 hmono hus)

end Reg

end NcAnyData

/-! ## 4. The witness with Proposition 4.7 -/

/-- **Witness**: for the `J` of `ncAnyWit` (outside the class `NcJData`) and the centre
`u(y) = y₀ e₀` (along which `J` is not constant), an atlas and gluing data exist, and for them
and `δ_n = n + 1` the linearization of `f_u` at every smooth point is sc-Fredholm of index `2`,
and Propositions 4.7, 4.23, 4.25 and 4.8 hold in memoir form on the sc-spaces at `u`. -/
theorem ncAny_witness_4_7 :
    ∃ (A : SectionAtlas (E := NcJR2) sphere3 (fun _ => (0 : NcJR2))) (G : GlueData A),
      (∀ D : NcJData NcJR2, D.acs.J ≠ ncAnyWit.acs.J) ∧
      ncAnyWit.acs.J (ncJ_witU (show sphere3.S from pt 0)) ≠
        ncAnyWit.acs.J (ncJ_witU (show sphere3.S from pt 1)) ∧
      (∀ (x : (ncJ_secSc ncJ_witU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) 1)
        (hx : x ∈ (ncJ_secSc ncJ_witU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).lvlSet univ 1)
        (hs : x ∈ (ncJ_secSc ncJ_witU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).smoothLvl 1),
        IsScFredholm (derivOpAt (ncAnyWit.isScSmooth_uFu G _ _ _ contMDiff_ncJ_witU) hx hs) ∧
          scIndex (derivOpAt (ncAnyWit.isScSmooth_uFu G _ _ _ contMDiff_ncJ_witU) hx hs) = 2) ∧
      Prop_4_7 univ (ncAnyWit.uFu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU) ∧
      Prop_4_23 univ (ncAnyWit.uFu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU)
        ⊥ ⊤ (ncAnyWit.isScSmooth_uFu G _ _ _ contMDiff_ncJ_witU) ∧
      Prop_4_25 univ (ncAnyWit.uFu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU)
        ⊥ ⊤ ∧
      Prop_4_8 univ (ncAnyWit.uFu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU) := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := NcJR2) (0 : NcJR2)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  refine ⟨A, G, ncAnyWit_not_class, ncAnyWit_J_witU_ne, fun x hx hs => ?_,
    ncAnyWit.prop_4_7_uFu G _ _ _ _,
    ncAnyWit.prop_4_23_uFu G _ _ _ _ ncFull_δ_pos, ncAnyWit.prop_4_25_uFu G _ _ _ _,
    ncAnyWit.prop_4_8_uFu G _ _ _ _ ncFull_δ_pos⟩
  obtain ⟨h1, h2, -⟩ :=
    ncAnyWit.derivOpAt_uFu_isScFredholm G _ _ _ contMDiff_ncJ_witU ncFull_δ_pos hx hs
  rw [ncJ_finrank_R2] at h2
  exact ⟨h1, by exact_mod_cast h2⟩

end GWMemoir
