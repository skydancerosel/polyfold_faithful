import GWMemoir.NcJGenMap

/-!
# The regularizing clause of Proposition 4.7 for the class `NcJData` at a smooth centre `u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
for the section `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` of `GWMemoir.NcJGenMap`.

Write `t = λ η`, `a = λ u`.  Pointwise `f_0(u + η) = C(a + t) Φ(a) Γ(t) g(η)` with
`g(η) = Φ(a)⁻¹ f_u(η)` (`uW_eq_chain`).  If `f_u(η)` is of class `(3+m, δ_{m+1})` for `η` of
class `(3+m, δ_m)`, so is `g(η)`, and so is `f_0(u + η)`: the coefficients `Γ(t) − 1` and
`C(a + t) − 1` are of class `(3+m, δ_m)`, and the product
`H^{3+m,δ_m} · H^{3+m,δ_{m+1}} ⊂ H^{3+m,δ_{m+1}}` holds (`mulUp`).  Since
`f_0(u + η) = L_{u+η}(u + η)` for the frozen operator `L` (`NcJData.regL`), the regularity of
the frozen operator at every point (`NcJData.frozenAt`) gives `u + η`, hence `η`, of class
`(4+m, δ_{m+1})`.

* **`regularizing_uF`**: the regularizing clause;
* **`prop_4_7_uF`**: Proposition 4.7 in full memoir form for `f_u`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcJData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcJData E)

/-! ## 1. A coefficient of level `n` times a form of level `n + 1` -/

section MulUp

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {M : ℝ → E →L[ℝ] E} (hM : ContDiff ℝ ∞ M) (hM0 : M 0 = 0) (lam : E →L[ℝ] ℝ)

/-- The product `H^{3+n,δ_n} × H^{3+n,δ_{n+1}} → H^{3+n,δ_{n+1}}`. -/
def mulUpL (n : ℕ) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ]
    H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) →L[ℝ]
      H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  (ContinuousLinearMap.compL ℝ _ _ _ (inclH (Neck.δ_nonneg δ h0 hmono (n + 1))
    (add_nonneg (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono (n + 1))) le_rfl
    (le_add_of_nonneg_left (Neck.δ_nonneg δ h0 hmono n)))).comp
      (SobAlg.mulL (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 2 + (n + 1))
        (by omega : 2 + (n + 1) ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
        (Neck.δ_nonneg δ h0 hmono (n + 1)))

lemma val_mulUpL (n : ℕ) (a : H (3 + n) (Neck.δ_nonneg δ h0 hmono n))
    (b : H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))) :
    (H.val (mulUpL δ h0 hmono n a b) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => H.val a x * H.val b x :=
  SobAlg.val_mulH (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 2 + (n + 1))
    (by omega : 2 + (n + 1) ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (Neck.δ_nonneg δ h0 hmono (n + 1)) a b

/-- The block `o = (i, d, k)` of `w ↦ M(T v) w`, `v` of level `n`, `w` of level `n + 1`. -/
def mulUpBlock (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    (fibreBlocks A δ h0 hmono) (n + 1) →L[ℝ] H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  ∑ k', (mulUpL δ h0 hmono n
      (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')).comp
    ((ContinuousLinearMap.proj (o.1, o.2.1, k')).comp (ContinuousLinearMap.fst ℝ _ _))

/-- **Multiplication of a form of level `n + 1` by `M(λ ∘ η)`, `η` of level `n`.** -/
def mulUp (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono) (n + 1) →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1) :=
  (ContinuousLinearMap.pi fun o => mulUpBlock G δ h0 hmono hM hM0 lam n v o).prod 0

lemma coeFn_mulUp (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) (n + 1)) (o : Ix A) :
    (H.val ((mulUp G δ h0 hmono hM hM0 lam n v w).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ k', ncBlock_g M o.2.2 k'
        (H.val (ncBlock_evalL sphere3_chartsOnto G δ h0 hmono n lam o.1 v) x) *
          H.val (w.1 (o.1, o.2.1, k')) x := by
  have e0 : (mulUp G δ h0 hmono hM hM0 lam n v w).1 o = ∑ k', mulUpL δ h0 hmono n
      (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
        (w.1 (o.1, o.2.1, k')) := by
    change mulUpBlock G δ h0 hmono hM hM0 lam n v o w = _
    rw [mulUpBlock, _root_.sum_apply]
    rfl
  rw [e0]
  have e : H.val (∑ k', mulUpL δ h0 hmono n
      (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
        (w.1 (o.1, o.2.1, k'))) =
      ∑ k', H.val (mulUpL δ h0 hmono n
        (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
          (w.1 (o.1, o.2.1, k'))) :=
    map_sum (valCLM (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))) _ _
  rw [e]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun k' => H.val
      (mulUpL δ h0 hmono n
        (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
          (w.1 (o.1, o.2.1, k'))),
    ae_all_iff.2 fun k' => val_mulUpL δ h0 hmono n
      (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
        (w.1 (o.1, o.2.1, k')),
    ae_all_iff.2 fun k' => SobAlg.val_compH (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
      (contDiff_ncBlock_g hM o.2.2 k') (ncBlock_g_zero hM0 o.2.2 k')
      (ncBlock_evalL sphere3_chartsOnto G δ h0 hmono n lam o.1 v)] with x h1 h2 h3
  rw [h1]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [h2 k', ncBlock_coefH, h3 k']

/-- **On level `0` the product is `ncBlock_mulFormL`.** -/
lemma toBase_mulUp (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) (n + 1)) :
    (fibreBlocks A δ h0 hmono).toBase (n + 1) (mulUp G δ h0 hmono hM hM0 lam n v w) =
      ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono hM hM0 lam 0
        ((blocks A δ h0 hmono).toBase n v) ((fibreBlocks A δ h0 hmono).toBase (n + 1) w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_fibre_toBase (n + 1) _ o).trans (Lp.ext ?_)
  filter_upwards [coeFn_mulUp G δ h0 hmono hM hM0 lam n v w o,
    ncBlock_coeFn_mulFormL sphere3_chartsOnto G δ h0 hmono hM hM0 lam 0
      ((blocks A δ h0 hmono).toBase n v) ((fibreBlocks A δ h0 hmono).toBase (n + 1) w) o]
    with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [ncBlock_val_evalL_toBase sphere3_chartsOnto G δ h0 hmono n lam o.1 v]
  exact Finset.sum_congr rfl fun k' _ => by rw [val_fibre_toBase]

end MulUp

/-! ## 2. `f_0(u + η)` from `g(η)` -/

section Chain

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- `Φ_a Γ(t) w` on level `0`, `t` read off `v`. -/
def up0 (v : (blocks A δ h0 hmono) 0) (w : (fibreBlocks A δ h0 hmono) 0) :
    (fibreBlocks A δ h0 hmono) 0 :=
  D.mulPhi hus A δ h0 hmono 0 (w + ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono
    D.contDiff_MG D.MG_zero D.lam 0 v w)

/-- **`Γ(a + t)⁻¹ Φ_a Γ(t) w` on level `0`.** -/
def chain0 (v : (blocks A δ h0 hmono) 0) (w : (fibreBlocks A δ h0 hmono) 0) :
    (fibreBlocks A δ h0 hmono) 0 :=
  D.up0 G δ h0 hmono hus v w + ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono
    D.contDiff_M1 D.M1_zero D.lam 0 (v + Pu δ h0 hmono hus 0)
      (D.up0 G δ h0 hmono hus v w)

/-- `Φ_a Γ(t) w` for `v` of level `n` and `w` of level `n + 1`. -/
def upN (n : ℕ) (v : (blocks A δ h0 hmono) n) (w : (fibreBlocks A δ h0 hmono) (n + 1)) :
    (fibreBlocks A δ h0 hmono) (n + 1) :=
  D.mulPhi hus A δ h0 hmono (n + 1)
    (w + mulUp G δ h0 hmono D.contDiff_MG D.MG_zero D.lam n v w)

/-- **`Γ(a + t)⁻¹ Φ_a Γ(t) w` for `v` of level `n` and `w` of level `n + 1`.** -/
def chainN (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) (n + 1)) : (fibreBlocks A δ h0 hmono) (n + 1) :=
  D.upN G δ h0 hmono hus n v w + mulUp G δ h0 hmono D.contDiff_M1 D.M1_zero D.lam n (v + Pu δ h0
      hmono hus n) (D.upN G δ h0 hmono hus n v w)

lemma toBase_chainN (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) (n + 1)) :
    (fibreBlocks A δ h0 hmono).toBase (n + 1) (D.chainN G δ h0 hmono hus n v w) =
      D.chain0 G δ h0 hmono hus ((blocks A δ h0 hmono).toBase n v)
        ((fibreBlocks A δ h0 hmono).toBase (n + 1) w) := by
  have hup : (fibreBlocks A δ h0 hmono).toBase (n + 1) (D.upN G δ h0 hmono hus n v w) =
      D.up0 G δ h0 hmono hus ((blocks A δ h0 hmono).toBase n v)
        ((fibreBlocks A δ h0 hmono).toBase (n + 1) w) := by
    rw [upN, up0, ncGen_toBase_mulF, map_add, toBase_mulUp]
  rw [chainN, chain0, map_add, toBase_mulUp, hup, map_add, toBase_Pu,
    Pu_zero]

/-- **`f_0(u + η) = Γ(a + t)⁻¹ Φ_a Γ(t) g(η)` on the blocks of level `0`.** -/
theorem uW_eq_chain {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    D.chain0 G δ h0 hmono hus v (D.uGL G δ h0 hmono hus 0 v) =
      D.uW G δ h0 hmono hus 0 v := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  obtain ⟨η, hc, hr⟩ := ncJ_rep_of_mem δ h0 hmono hv
  have hr' : IsRep (η + u) (v + Pu δ h0 hmono hus 0) := by
    rw [Pu_zero]; exact hr.add (isRep_smoothBlocks A δ h0 hmono hus)
  have hg := D.isFormRep_uGL G δ h0 hmono hus hc hr
  have h1 := hg.add (ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_MG
      D.MG_zero D.lam hnn (fun _ => rfl) hr hg)
  have h2 := ncGen_isFormRep_mulF δ h0 hmono (D.isSmoothMat_Phiv hus) h1
  have h3 := h2.add (ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_M1
      D.M1_zero D.lam hnn (fun _ => rfl) hr' h2)
  have hW := D.isFormRep_FL G δ h0 hmono (ncJ_isContSection_add hus hc) hr'
  refine h3.unique (ncJ_rep_congr hW (funext fun y => ?_))
  ext1 e
  have hΦ : ∀ x : E, D.Phi (D.lam (u y)) (D.gam (D.lam (η y)) (D.C (D.lam (η y))
      (D.PhiInv (D.lam (u y)) x))) = x := fun x => by
    rw [gam_C_apply, Phi_PhiInv_apply]
  simp only [Pi.add_apply, add_apply, ContinuousLinearMap.comp_apply, MG, sub_apply,
    gam_zero, ContinuousLinearMap.id_apply, M1, C_zero, Fg, Phiv, PhiInvv, F_apply]
  rw [add_comm u η]
  have hk : ∀ x : E, x + (D.gam (D.lam (η y)) x - x) = D.gam (D.lam (η y)) x := fun x => by
    abel
  rw [hk, hΦ]
  abel

end Chain

/-! ## 3. The regularizing clause -/

section Reg

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

lemma ncJ_toBase_ptL_succ (m : ℕ) :
    (secSc A δ h0 hmono).toBase (m + 1) (ncJ_ptL δ h0 hmono hus (m + 1)) =
      (secSc A δ h0 hmono).toBase m (ncJ_ptL δ h0 hmono hus m) := by
  apply Subtype.ext
  rw [secSc_coe_toBase, secSc_coe_toBase]
  exact (toBase_Pu δ h0 hmono hus (m + 1)).trans (toBase_Pu δ h0 hmono hus m).symm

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
  set g := D.mulPhiInv hus A δ h0 hmono (m + 1) z.1
  have hg : (fibreBlocks A δ h0 hmono).toBase (m + 1) g = D.uGL G δ h0 hmono hus 0 v0 := by
    rw [ncGen_toBase_mulF, hz1, uFL,
      D.mulPhiInv_mulPhi hus A δ h0 hmono (D.uGL_mem G δ h0 hmono hus hv0mem)]
  set p : (secSc A δ h0 hmono) m := x + ncJ_ptL δ h0 hmono hus m
  have hW : (fibreBlocks A δ h0 hmono).toBase m (D.regL G δ h0 hmono m p.1 p.1) =
      (fibreBlocks A δ h0 hmono).toBase (m + 1) (D.chainN G δ h0 hmono hus m x.1 g) := by
    rw [D.toBase_chainN, hg, D.uW_eq_chain G δ h0 hmono hus hv0mem, ← D.FL_eq_regL]
    exact D.toBase_uW G δ h0 hmono hus m x.1
  obtain ⟨q, hq⟩ := D.frozenAt G δ h0 hmono m p p ⟨_, hW.symm⟩
  refine ⟨q - ncJ_ptL δ h0 hmono hus (m + 1), ?_⟩
  rw [map_sub, hq, ncJ_toBase_ptL_succ, map_add, add_sub_cancel_right]

/-- **Memoir Proposition 4.7, p. 102, in full memoir form, at an arbitrary smooth centre `u`**:
the section `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` of `sphere3`, `Q = E`, `J(w) = Φ(λ w) J₀ Φ(λ w)⁻¹`, from
`H^{3,δ₀}_c(S², u*TQ)` to the fibre at `u`, is sc-smooth and regularizing. -/
theorem prop_4_7_uF : Prop_4_7 univ (D.uF G δ h0 hmono hus) :=
  ⟨D.isScSmooth_uF G δ h0 hmono hus, fun m x _ hfx => D.regularizing_uF G δ h0 hmono hus m x hfx⟩

end Reg
