import GWMemoir.NcGenMap
import GWMemoir.NcFrozenReg

/-!
# The regularizing clause of Proposition 4.7 at an arbitrary smooth centre `u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
for the section `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` of `GWMemoir.NcGenMap` (`sphere3`,
`Q = ℝ⁴`, `J = jR4`, `u` smooth).

## The reduction to the frozen operator at `0`

Write `t = η₂`, `a = u₂`.  Pointwise, `f_0(u + η) = Γ(a + t)⁻¹ Φ_a Γ(t) g(η)` with
`g(η) = Φ_a⁻¹ f_u(η)`.  If `f_u(η)` is of class `(3+m, δ_{m+1})` for `η` of class `(3+m, δ_m)`,
so is `g(η)` (multiplication by the smooth `Φ_a⁻¹`), and so is `f_0(u + η)`: the coefficients
`Γ(t) − 1` and `Γ(a + t)⁻¹ − 1` are of class `(3+m, δ_m)`, and the product
`H^{3+m,δ_m} · H^{3+m,δ_{m+1}} ⊂ H^{3+m,δ_m + δ_{m+1}} ⊂ H^{3+m,δ_{m+1}}` holds
(`ncGen_mulUp`, from `GWMemoir.SobolevAlgebraH`).  Since `f_0(u + η) = L_{u+η}(u + η)` for the
frozen operator `L` of `GWMemoir.NcRegular`, the regularity of the frozen operator at every point
(`ncFR_frozenAt`) gives `u + η` of class `(4+m, δ_{m+1})`, hence `η`, as `u` is smooth.

## Main results

* `ncGen_mulUp`: multiplication of a form of level `n + 1` by `M(λ(v))` for `v` of level `n`;
  `ncGen_toBase_mulUp`: it agrees with `ncBlock_mulFormL` on level `0`.
* `ncGen_W_eq_chain`: on level `0`, `f_0(u + η)` is the chain `Γ(a + t)⁻¹ Φ_a Γ(t)` applied to `g(η)`.
* **`ncGen_regularizing`**: the regularizing clause.
* **`memoir_proposition_4_7_ncGen`**: Proposition 4.7 in full memoir form for `f_u`.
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

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {M : ℝ → Euc4 →L[ℝ] Euc4} (hM : ContDiff ℝ ∞ M) (hM0 : M 0 = 0) (lam : Euc4 →L[ℝ] ℝ)

/-- The product `H^{3+n,δ_n} × H^{3+n,δ_{n+1}} → H^{3+n,δ_{n+1}}`. -/
def ncGen_mulUpL (n : ℕ) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ]
    H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) →L[ℝ]
      H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  (ContinuousLinearMap.compL ℝ _ _ _ (inclH (Neck.δ_nonneg δ h0 hmono (n + 1))
    (add_nonneg (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono (n + 1))) le_rfl
    (le_add_of_nonneg_left (Neck.δ_nonneg δ h0 hmono n)))).comp
      (SobAlg.mulL (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 2 + (n + 1))
        (by omega : 2 + (n + 1) ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
        (Neck.δ_nonneg δ h0 hmono (n + 1)))

lemma ncGen_val_mulUpL (n : ℕ) (a : H (3 + n) (Neck.δ_nonneg δ h0 hmono n))
    (b : H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))) :
    (H.val (ncGen_mulUpL δ h0 hmono n a b) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => H.val a x * H.val b x :=
  SobAlg.val_mulH (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 2 + (n + 1))
    (by omega : 2 + (n + 1) ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (Neck.δ_nonneg δ h0 hmono (n + 1)) a b

/-- The block `o = (i, d, k)` of `w ↦ M(T v) w`, `v` of level `n`, `w` of level `n + 1`. -/
def ncGen_mulUpBlock (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    (fibreBlocks A δ h0 hmono) (n + 1) →L[ℝ] H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  ∑ k', (ncGen_mulUpL δ h0 hmono n
      (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')).comp
    ((ContinuousLinearMap.proj (o.1, o.2.1, k')).comp (ContinuousLinearMap.fst ℝ _ _))

/-- **Multiplication of a form of level `n + 1` by `M(λ ∘ η)`, `η` of level `n`.** -/
def ncGen_mulUp (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono) (n + 1) →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1) :=
  (ContinuousLinearMap.pi fun o => ncGen_mulUpBlock G δ h0 hmono hM hM0 lam n v o).prod 0

lemma ncGen_coeFn_mulUp (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) (n + 1)) (o : Ix A) :
    (H.val ((ncGen_mulUp G δ h0 hmono hM hM0 lam n v w).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ k', ncBlock_g M o.2.2 k'
        (H.val (ncBlock_evalL sphere3_chartsOnto G δ h0 hmono n lam o.1 v) x) *
          H.val (w.1 (o.1, o.2.1, k')) x := by
  have e0 : (ncGen_mulUp G δ h0 hmono hM hM0 lam n v w).1 o = ∑ k', ncGen_mulUpL δ h0 hmono n
      (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
        (w.1 (o.1, o.2.1, k')) := by
    change ncGen_mulUpBlock G δ h0 hmono hM hM0 lam n v o w = _
    rw [ncGen_mulUpBlock, _root_.sum_apply]
    rfl
  rw [e0]
  have e : H.val (∑ k', ncGen_mulUpL δ h0 hmono n
      (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
        (w.1 (o.1, o.2.1, k'))) =
      ∑ k', H.val (ncGen_mulUpL δ h0 hmono n
        (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
          (w.1 (o.1, o.2.1, k'))) :=
    map_sum (valCLM (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))) _ _
  rw [e]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun k' => H.val
      (ncGen_mulUpL δ h0 hmono n
        (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
          (w.1 (o.1, o.2.1, k'))),
    ae_all_iff.2 fun k' => ncGen_val_mulUpL δ h0 hmono n
      (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
        (w.1 (o.1, o.2.1, k')),
    ae_all_iff.2 fun k' => SobAlg.val_compH (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
      (contDiff_ncBlock_g hM o.2.2 k') (ncBlock_g_zero hM0 o.2.2 k')
      (ncBlock_evalL sphere3_chartsOnto G δ h0 hmono n lam o.1 v)] with x h1 h2 h3
  rw [h1]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [h2 k', ncBlock_coefH, h3 k']

/-- **On level `0` the product is `ncBlock_mulFormL`.** -/
lemma ncGen_toBase_mulUp (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) (n + 1)) :
    (fibreBlocks A δ h0 hmono).toBase (n + 1) (ncGen_mulUp G δ h0 hmono hM hM0 lam n v w) =
      ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono hM hM0 lam 0
        ((blocks A δ h0 hmono).toBase n v) ((fibreBlocks A δ h0 hmono).toBase (n + 1) w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_fibre_toBase (n + 1) _ o).trans (Lp.ext ?_)
  filter_upwards [ncGen_coeFn_mulUp G δ h0 hmono hM hM0 lam n v w o,
    ncBlock_coeFn_mulFormL sphere3_chartsOnto G δ h0 hmono hM hM0 lam 0
      ((blocks A δ h0 hmono).toBase n v) ((fibreBlocks A δ h0 hmono).toBase (n + 1) w) o]
    with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [ncBlock_val_evalL_toBase sphere3_chartsOnto G δ h0 hmono n lam o.1 v]
  exact Finset.sum_congr rfl fun k' _ => by rw [val_fibre_toBase]

end MulUp

/-! ## 2. `f_0(u + η)` from `g(η)` -/

section Chain

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)

/-- `Φ_a Γ(t) w` on level `0`, `t` read off `v`. -/
def ncGen_up0 (v : (blocks A δ h0 hmono) 0) (w : (fibreBlocks A δ h0 hmono) 0) :
    (fibreBlocks A δ h0 hmono) 0 :=
  ncGen_mulPhi hus A δ h0 hmono 0 (w + ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono
    contDiff_ncGen_MG ncGen_MG_zero (pr4 2) 0 v w)

/-- **`Γ(a + t)⁻¹ Φ_a Γ(t) w` on level `0`.** -/
def ncGen_chain0 (v : (blocks A δ h0 hmono) 0) (w : (fibreBlocks A δ h0 hmono) 0) :
    (fibreBlocks A δ h0 hmono) 0 :=
  ncGen_up0 G δ h0 hmono hus v w + ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono
    contDiff_ncBlock_M1 ncBlock_M1_zero (pr4 2) 0 (v + ncGen_P δ h0 hmono hus 0)
      (ncGen_up0 G δ h0 hmono hus v w)

/-- `Φ_a Γ(t) w` for `v` of level `n` and `w` of level `n + 1`. -/
def ncGen_upN (n : ℕ) (v : (blocks A δ h0 hmono) n) (w : (fibreBlocks A δ h0 hmono) (n + 1)) :
    (fibreBlocks A δ h0 hmono) (n + 1) :=
  ncGen_mulPhi hus A δ h0 hmono (n + 1)
    (w + ncGen_mulUp G δ h0 hmono contDiff_ncGen_MG ncGen_MG_zero (pr4 2) n v w)

/-- **`Γ(a + t)⁻¹ Φ_a Γ(t) w` for `v` of level `n` and `w` of level `n + 1`.** -/
def ncGen_chainN (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) (n + 1)) : (fibreBlocks A δ h0 hmono) (n + 1) :=
  ncGen_upN G δ h0 hmono hus n v w + ncGen_mulUp G δ h0 hmono contDiff_ncBlock_M1
    ncBlock_M1_zero (pr4 2) n (v + ncGen_P δ h0 hmono hus n) (ncGen_upN G δ h0 hmono hus n v w)

lemma ncGen_toBase_chainN (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) (n + 1)) :
    (fibreBlocks A δ h0 hmono).toBase (n + 1) (ncGen_chainN G δ h0 hmono hus n v w) =
      ncGen_chain0 G δ h0 hmono hus ((blocks A δ h0 hmono).toBase n v)
        ((fibreBlocks A δ h0 hmono).toBase (n + 1) w) := by
  have hup : (fibreBlocks A δ h0 hmono).toBase (n + 1) (ncGen_upN G δ h0 hmono hus n v w) =
      ncGen_up0 G δ h0 hmono hus ((blocks A δ h0 hmono).toBase n v)
        ((fibreBlocks A δ h0 hmono).toBase (n + 1) w) := by
    rw [ncGen_upN, ncGen_up0, ncGen_toBase_mulF, map_add, ncGen_toBase_mulUp]
  rw [ncGen_chainN, ncGen_chain0, map_add, ncGen_toBase_mulUp, hup, map_add, ncGen_toBase_P,
    ncGen_P_zero]

/-- **`f_0(u + η) = Γ(a + t)⁻¹ Φ_a Γ(t) g(η)` on the blocks of level `0`.** -/
theorem ncGen_W_eq_chain {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    ncGen_chain0 G δ h0 hmono hus v (ncGen_GL G δ h0 hmono hus 0 v) =
      ncGen_W G δ h0 hmono hus 0 v := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  obtain ⟨η, hc, hr⟩ := ncGen_rep_of_mem δ h0 hmono hv
  have hr' : IsRep (η + u) (v + ncGen_P δ h0 hmono hus 0) := by
    rw [ncGen_P_zero]; exact hr.add (isRep_smoothBlocks A δ h0 hmono hus)
  have hg := ncGen_isFormRep_GL G δ h0 hmono hus hc hr
  have h1 := hg.add (ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono contDiff_ncGen_MG
    ncGen_MG_zero (pr4 2) hnn (fun _ => rfl) hr hg)
  have h2 := ncGen_isFormRep_mulF δ h0 hmono (ncGen_isSmoothMat_Phi hus) h1
  have h3 := h2.add (ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1
    ncBlock_M1_zero (pr4 2) hnn (fun _ => rfl) hr' h2)
  have hW := ncBlock_isFormRep G δ h0 hmono (ncGen_isContSection_add hus hc) hr'
  refine h3.unique (ncGen_rep_congr hW (funext fun y => ?_))
  ext1 e
  have hΦ : ∀ x : Euc4, ncMap_Phi (u y 2) (ncGam (η y 2) (ncGinv (η y 2)
      (ncMap_PhiInv (u y 2) x))) = x := fun x => by
    rw [ncMap_ncGam_ncGinv_apply, ncMap_Phi_PhiInv_apply]
  simp only [Pi.add_apply, add_apply, ContinuousLinearMap.comp_apply, ncGen_MG, sub_apply,
    ncGen_ncGam_zero, ContinuousLinearMap.id_apply, ncBlock_M1, ncGinv_zero, ncGen_g,
    ncGen_Phi, PiLp.proj_apply, ncF_apply, PiLp.add_apply]
  rw [add_comm u η]
  have hk : ∀ x : Euc4, x + (ncGam (η y 2) x - x) = ncGam (η y 2) x := fun x => by abel
  rw [hk, hΦ]
  abel

end Chain

/-! ## 3. The regularizing clause -/

section Reg

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)

lemma ncGen_toBase_ptL (m : ℕ) :
    (secSc A δ h0 hmono).toBase (m + 1) (ncFull_ptL δ h0 hmono hus (m + 1)) =
      (secSc A δ h0 hmono).toBase m (ncFull_ptL δ h0 hmono hus m) := by
  apply Subtype.ext
  rw [secSc_coe_toBase, secSc_coe_toBase]
  exact (ncGen_toBase_P δ h0 hmono hus (m + 1)).trans (ncGen_toBase_P δ h0 hmono hus m).symm

/-- **The regularizing clause of Proposition 4.7 for `f_u`**: if `f_u(η)` is of class
`(3+m, δ_{m+1})` for `η` of class `(3+m, δ_m)`, then `η` is of class `(4+m, δ_{m+1})`. -/
theorem ncGen_regularizing (m : ℕ) (x : (secSc A δ h0 hmono) m)
    (hfx : ncGen_F G δ h0 hmono hus ((secSc A δ h0 hmono).toBase m x) ∈
      range ((ncGen_fibSc hus A δ h0 hmono).toBase (m + 1))) :
    (secSc A δ h0 hmono).toBase m x ∈ range ((secSc A δ h0 hmono).toBase (m + 1)) := by
  obtain ⟨z, hz⟩ := hfx
  set v0 := (blocks A δ h0 hmono).toBase m x.1 with hv0
  have hv0mem : v0 ∈ sectionSpace A δ h0 hmono := by
    rw [hv0, ← secSc_coe_toBase]; exact ((secSc A δ h0 hmono).toBase m x).2
  have hz1 : (fibreBlocks A δ h0 hmono).toBase (m + 1) z.1 = ncGen_FL G δ h0 hmono hus 0 v0 := by
    have := congrArg Subtype.val hz
    rw [ncGen_fibSc_coe_toBase] at this
    rw [this, hv0, ← secSc_coe_toBase]
    rfl
  set g := ncGen_mulPhiInv hus A δ h0 hmono (m + 1) z.1
  have hg : (fibreBlocks A δ h0 hmono).toBase (m + 1) g = ncGen_GL G δ h0 hmono hus 0 v0 := by
    rw [ncGen_toBase_mulF, hz1, ncGen_FL,
      ncGen_mulPhiInv_mulPhi hus A δ h0 hmono (ncGen_GL_mem G δ h0 hmono hus hv0mem)]
  set p : (secSc A δ h0 hmono) m := x + ncFull_ptL δ h0 hmono hus m
  have hW : (fibreBlocks A δ h0 hmono).toBase m (ncReg_L G δ h0 hmono m p.1 p.1) =
      (fibreBlocks A δ h0 hmono).toBase (m + 1) (ncGen_chainN G δ h0 hmono hus m x.1 g) := by
    rw [ncGen_toBase_chainN, hg, ncGen_W_eq_chain G δ h0 hmono hus hv0mem, ← ncReg_FL_eq]
    exact ncGen_toBase_W G δ h0 hmono hus m x.1
  obtain ⟨q, hq⟩ := ncFR_frozenAt G δ h0 hmono m p p ⟨_, hW.symm⟩
  refine ⟨q - ncFull_ptL δ h0 hmono hus (m + 1), ?_⟩
  rw [map_sub, hq, ncGen_toBase_ptL, map_add, add_sub_cancel_right]

/-- **Memoir Proposition 4.7, p. 102, in full memoir form, at an arbitrary smooth centre `u`**:
the section `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` of `sphere3`, `Q = ℝ⁴`, `J = jR4`, from
`H^{3,δ₀}_c(S², u*TQ)` to the fibre at `u`, is sc-smooth and regularizing. -/
theorem memoir_proposition_4_7_ncGen : Prop_4_7 univ (ncGen_F G δ h0 hmono hus) :=
  ⟨ncGen_isScSmooth G δ h0 hmono hus, fun m x _ hfx => ncGen_regularizing G δ h0 hmono hus m x hfx⟩

end Reg

end GWMemoir
