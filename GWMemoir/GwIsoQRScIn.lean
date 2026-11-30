import GWMemoir.GwIsoQRevOp
import GWMemoir.GwIsoQInSc
import GWMemoir.GwIsoQOutSc

/-!
# The reverse reading `In'` and the constant term as sc-operators

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism, pp. 45–47), the scale of `H^{3,δ₀}_c` (p. 66) and Theorem 3.13 (pp. 69–70), at the
self-node of `sphereNode`, for the reverse transition `(b, w) ↦ Q_b w` of
`GWMemoir.GwIsoQRevOp`, `Q_b = Out_{a'} ∘ Sh'_{p'(b)} ∘ In' + V ∘ ev_{e₂}`.

The two `b`-independent pieces of `Q_b` that read `w` are placed on every level.

* For `w` on level `m` of `SE = H^{3+m,δ_m}_c`, the section `η_w` is locally `H^{3+m}` off
  `±e₂` (`gwIsoMixL_eta_lvl`), so the lift `W_w` of `⊕_{a₀} η_w` is locally `H^{3+m}` on `ℂ`
  (`gwIsoMixL_sobInvAt_lift`), and the cut-off coordinates
  `ρ_{S₁}(s) · e_k*(W_w(s + it) - η_w(e₂))` lie in `H^{3+m,d}(ℝ × S¹)` for every `d ≥ 0`.
  This gives `In'_k : SE → Zs δ' 3` (`gwIsoQRS_InSc`), for any strictly increasing weights
  `δ'_m ≥ 0`, with the almost everywhere formula `gwIsoQRS_InSc_ae`.
* The constant section `c` lies on every level (its blocks are those of a section which is
  smooth and constant near `±e₂`), so `w ↦ V(η_w(e₂))` is an sc-operator `SE → SE`
  (`gwIsoQRS_CstSc`).

The splicing `Out_{a'}` of the coordinate `k` at the auxiliary parameter `a'` is
`gwIsoQOS_OutSc` at `a'` (`GWMemoir.GwIsoQOutSc`); no new work is needed for it.

* `gwIsoQRS_Wc_sobInvAt_lvl`, `gwIsoQRS_InF_exists_lvl`: regularity of order `k`.
* `gwIsoQRS_InLvl`: the `k`-th coordinate of `In'` on level `m`, a bounded operator.
* **`gwIsoQRS_InSc`**, **`gwIsoQRS_InSc_ae`**, `gwIsoQRS_InSc_zero_ae`.
* `gwIsoQRS_cst_lvl`, **`gwIsoQRS_CstSc`**, `gwIsoQRS_CstSc_zero`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The reading at order `k` -/

section Order

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a₀ : ℂ} {ha0 : a₀ ≠ 0} {ha : ‖a₀‖ < 1 / 2} {β : ℝ → ℝ}

local notation "nE" => Module.finrank ℝ E

/-- **`W - η(e₂)` is locally `H^k` at every point of `ℂ`** when `η` is locally `H^k` off
`±e₂`. -/
lemma gwIsoQRS_Wc_sobInvAt_lvl (hβ : IsCutoff β) {k : ℕ} {η : S2 → E}
    (hη : GwIsoMixLSec k η) (ζ : ℂ) : SobInvAt sobInv_Lℂ k (gwIsoQR_Wc ha0 ha β η) ζ := by
  have h := (gwIsoMixL_sobInvAt_lift ha0 ha hβ hη ζ).add
    (sobInvAt_const sobInv_Lℂ (-η (pt 2)) ζ)
  refine h.congr (Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply, gwIsoQR_Wc, sub_eq_add_neg]
  rfl

/-- The same on the strip. -/
lemma gwIsoQRS_Wc_sobInvAt_cyl (hβ : IsCutoff β) {k : ℕ} {η : S2 → E}
    (hη : GwIsoMixLSec k η) (p : ℝ × ℝ) :
    SobInvAt saGL k (fun q : ℝ × ℝ => gwIsoQR_Wc ha0 ha β η ⟨q.1, q.2⟩) p := by
  have hL : ∀ q : ℝ × ℝ, sobInv_Lℂ q = ⟨q.1, q.2⟩ := fun q => by
    apply Complex.ext <;> simp [sobInv_Lℂ]
  have h := (gwIsoQRS_Wc_sobInvAt_lvl (ha0 := ha0) (ha := ha) hβ hη (sobInv_Lℂ p)).comp
    (L₁ := saGL) (ψ := fun q => sobInv_Lℂ q) (φ := fun ζ => sobInv_Lℂ.symm ζ) (w := p) rfl
    (Eventually.of_forall fun q => ⟨sobInv_Lℂ.contDiff.contDiffAt, by simp,
      (sobInv_Lℂ.symm : ℂ →L[ℝ] ℝ × ℝ).differentiableAt⟩)
  refine h.congr (Eventually.of_forall fun q => ?_)
  simp only [comp_apply, hL]

/-- **The coordinates of the reading lie in `H^{k,d}(ℝ × S¹)`** when `η` is locally `H^k` off
`±e₂`, for every `S₁` and every weight `d ≥ 0`. -/
theorem gwIsoQRS_InF_exists_lvl (hβ : IsCutoff β) (S₁ : ℝ) {k : ℕ} {η : S2 → E}
    (hη : GwIsoMixLSec k η) (i : Fin nE) {d : ℝ} (hd : 0 ≤ d) :
    ∃ u : H k hd, (valCLM k hd u : ℝ × ℝ → ℝ) =ᵐ[cyl] gwIsoQR_InF ha0 ha β S₁ η i := by
  have hF0 : ∀ x : ℝ × ℝ, x.1 ∉ Icc (-(S₁ + 1)) (S₁ + 1) →
      gwIsoQR_InF ha0 ha β S₁ η i x = 0 :=
    fun x hx => by rw [gwIsoQR_InF, gwIsoQ_rho_zero_of_notMem hx, zero_mul]
  have hF : ∀ z, SobInvAt saGL k (gwIsoQR_InF ha0 ha β S₁ η i) z := fun z =>
    (gwIsoIR_sobInvAt_clm (gwIsoQRS_Wc_sobInvAt_cyl hβ hη z) (crdL i)).smul
      (h := fun p : ℝ × ℝ => gwIsoQ_rho S₁ p.1)
      (Eventually.of_forall fun _ => ((gwIsoQ_rho_contDiff S₁).comp contDiff_fst).contDiffAt)
  exact gwIsoIL_good_per (fun s t n => gwIsoQR_InF_per S₁ η i s t n) hF0 hF hd

end Order

/-! ## 2. The reading on level `m` -/

section Lvl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A)
  {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "nE" => Module.finrank ℝ E

include hS hβ in
/-- **On level `m` the coordinates of the reading lie in `H^{3+m,d}`.** -/
theorem gwIsoQRS_InL_exists (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (v : SE m) :
    ∃ u : H (3 + m) hd, (valCLM (3 + m) hd u : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQR_InF ha0 ha β S₁ (gwIsoU_eta hD ((SE).toBase m v)) i :=
  gwIsoQRS_InF_exists_lvl hβ S₁ (gwIsoMixL_eta_lvl hD hS ⟨v, rfl⟩) i hd

/-- The chosen element of `H^{3+m,d}`. -/
def gwIsoQRS_InLU (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (v : SE m) :
    H (3 + m) hd :=
  (gwIsoQRS_InL_exists hD hS ha0 ha hβ S₁ i m hd v).choose

lemma gwIsoQRS_InLU_ae (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (v : SE m) :
    (valCLM (3 + m) hd (gwIsoQRS_InLU hD hS ha0 ha hβ S₁ i m hd v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQR_InF ha0 ha β S₁ (gwIsoU_eta hD ((SE).toBase m v)) i :=
  (gwIsoQRS_InL_exists hD hS ha0 ha hβ S₁ i m hd v).choose_spec

/-- **Uniqueness** on level `m`. -/
lemma gwIsoQRS_InLU_eq_of_ae (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (v : SE m)
    {u : H (3 + m) hd}
    (hu : (valCLM (3 + m) hd u : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQR_InF ha0 ha β S₁ (gwIsoU_eta hD ((SE).toBase m v)) i) :
    gwIsoQRS_InLU hD hS ha0 ha hβ S₁ i m hd v = u :=
  valCLM_injective (Lp.ext ((gwIsoQRS_InLU_ae hD hS ha0 ha hβ S₁ i m hd v).trans hu.symm))

/-- The `k`-th coordinate of the reading on level `m`, as a linear map. -/
def gwIsoQRS_InLLin (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    SE m →ₗ[ℝ] H (3 + m) hd where
  toFun := gwIsoQRS_InLU hD hS ha0 ha hβ S₁ i m hd
  map_add' v v' := by
    refine gwIsoQRS_InLU_eq_of_ae hD hS ha0 ha hβ S₁ i m hd _ ((val_add_ae _ _).trans ?_)
    filter_upwards [gwIsoQRS_InLU_ae hD hS ha0 ha hβ S₁ i m hd v,
      gwIsoQRS_InLU_ae hD hS ha0 ha hβ S₁ i m hd v'] with p h2 h3
    rw [gwIsoQ_InSc_val_eq, gwIsoQ_InSc_val_eq, h2, h3, map_add, gwIsoIC_eta_add hD]
    exact (gwIsoQR_InF_add S₁ _ _ i p).symm
  map_smul' c v := by
    refine gwIsoQRS_InLU_eq_of_ae hD hS ha0 ha hβ S₁ i m hd _ ((val_smul_ae _ _).trans ?_)
    filter_upwards [gwIsoQRS_InLU_ae hD hS ha0 ha hβ S₁ i m hd v] with p h2
    rw [gwIsoQ_InSc_val_eq, h2, RingHom.id_apply, map_smul, gwIsoIC_eta_smul hD c]
    exact (gwIsoQR_InF_smul S₁ c _ i p).symm

/-- **The `k`-th coordinate of the reading on level `m`**, a bounded operator
`SE_m → H^{3+m,d}` (closed graph through the point values on level `0`). -/
def gwIsoQRS_InLvl (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    SE m →L[ℝ] H (3 + m) hd :=
  gwIsoQ_clmOfAe (gwIsoQRS_InLLin hD hS ha0 ha hβ S₁ i m hd)
    (fun v => gwIsoQR_InF ha0 ha β S₁ (gwIsoU_eta hD ((SE).toBase m v)) i)
    (fun v => gwIsoQRS_InLU_ae hD hS ha0 ha hβ S₁ i m hd v)
    (fun p => (gwIsoQR_InF_continuous hD ha0 ha S₁ i p).comp ((SE).toBase m).continuous)

lemma gwIsoQRS_InLvl_ae (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (v : SE m) :
    (valCLM (3 + m) hd (gwIsoQRS_InLvl hD hS ha0 ha hβ S₁ i m hd v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQR_InF ha0 ha β S₁ (gwIsoU_eta hD ((SE).toBase m v)) i :=
  gwIsoQRS_InLU_ae hD hS ha0 ha hβ S₁ i m hd v

end Lvl

/-! ## 3. The reading as an sc-operator -/

section Sc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A)
  {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ')

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "nE" => Module.finrank ℝ E

/-- **The `k`-th coordinate of the reverse reading as an sc-operator** `In'_k : SE → Zs δ' 3`:
on level `m` it is `w ↦ ρ_{S₁} · e_k*(W_w - η_w(e₂))` from `H^{3+m,δ_m}_c` into
`H^{3+m,δ'_m}(ℝ × S¹)`. -/
def gwIsoQRS_InSc (S₁ : ℝ) (i : Fin nE) : ScOperator (SE) (Zs δ' h0' hmono' 3) where
  lvl m := gwIsoQRS_InLvl hD hS ha0 ha hβ S₁ i m (δ_nonneg δ' h0' hmono' m)
  incl_comm m x := by
    apply valCLM_injective
    refine Lp.ext ?_
    have h1 := gwIsoQRS_InLvl_ae hD hS ha0 ha hβ S₁ i (m + 1) (δ_nonneg δ' h0' hmono' (m + 1)) x
    have h2 := gwIsoQRS_InLvl_ae hD hS ha0 ha hβ S₁ i m (δ_nonneg δ' h0' hmono' m)
      ((SE).incl m x)
    rw [ScScale.toBase_succ] at h1
    exact h1.trans h2.symm

lemma gwIsoQRS_InSc_apply (S₁ : ℝ) (i : Fin nE) (m : ℕ) (v : SE m) :
    gwIsoQRS_InSc hD hS ha0 ha hβ δ' h0' hmono' S₁ i m v =
      gwIsoQRS_InLvl hD hS ha0 ha hβ S₁ i m (δ_nonneg δ' h0' hmono' m) v := rfl

/-- **The values of `In'_k` on level `m`**: almost everywhere they are the cut-off coordinates
of `W_w - η_w(e₂)`. -/
theorem gwIsoQRS_InSc_ae (S₁ : ℝ) (i : Fin nE) (m : ℕ) (v : SE m) :
    (valCLM (3 + m) (δ_nonneg δ' h0' hmono' m)
        (gwIsoQRS_InSc hD hS ha0 ha hβ δ' h0' hmono' S₁ i m v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQR_InF ha0 ha β S₁ (gwIsoU_eta hD ((SE).toBase m v)) i :=
  gwIsoQRS_InLvl_ae hD hS ha0 ha hβ S₁ i m _ v

/-- **Level `0` of `In'_k`**, almost everywhere. -/
theorem gwIsoQRS_InSc_zero_ae (S₁ : ℝ) (i : Fin nE) (v : SE 0) :
    (H.val (gwIsoQRS_InSc hD hS ha0 ha hβ δ' h0' hmono' S₁ i 0 v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQR_InF ha0 ha β S₁ (gwIsoU_eta hD v) i :=
  gwIsoQRS_InSc_ae hD hS ha0 ha hβ δ' h0' hmono' S₁ i 0 v

end Sc

/-! ## 4. The constant term as an sc-operator -/

section Cst

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD

/-- **The constant section `c` lies on every level**: its vector `V(c)` is the image of a point
of level `m`. -/
theorem gwIsoQRS_cst_lvl (m : ℕ) (c : E) :
    ∃ y : SE m, (SE).toBase m y = gwIsoQR_cst hD hS hF hβ ha0 ha1 c := by
  have hη : ∀ y, SobInvHloc (3 + m) (fun _ : S2 => c) y := fun _ => sobInvAt_const sobInv_LE2 c _
  have h2 : ∀ᶠ y in 𝓝 (pt 2), (fun _ : S2 => c) y = (fun _ : S2 => c) (pt 2) :=
    Eventually.of_forall fun _ => rfl
  have hn : ∀ᶠ y in 𝓝 (-pt 2), (fun _ : S2 => c) y = (fun _ : S2 => c) (-pt 2) :=
    Eventually.of_forall fun _ => rfl
  have hr := gwIsoMixL_isRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) m hS hη h2 hn
  have hr' : IsRep (A := A) (fun _ : S2 => c) (gwIsoQR_cst hD hS hF hβ ha0 ha1 c).1 := by
    have := (gwIsoU_eta_spec hD (gwIsoQR_cst hD hS hF hβ ha0 ha1 c)).2.2
    rwa [gwIsoQR_cst_eta] at this
  exact gwIsoMixL_onLvl_of_blocks hD m _ _ (gwIso_isRep_unique hr hr')

/-- **The constant term `w ↦ V(η_w(e₂))` as an sc-operator** `H^{3,δ₀}_c → H^{3,δ₀}_c`. -/
def gwIsoQRS_CstSc : ScOperator SE SE :=
  IsScOperator.toScOperator (gwIsoQOS_isScOperator_of_lvl
    ((gwIsoQR_cst hD hS hF hβ ha0 ha1).comp (gwIsoMix_evalCLM hD (pt 2)))
    (fun m _ => gwIsoQRS_cst_lvl hD hS hF hβ ha0 ha1 m _))

/-- **Level `0` of the constant term**: `w ↦ V(η_w(e₂))`. -/
lemma gwIsoQRS_CstSc_zero (w : SE 0) :
    gwIsoQRS_CstSc hD hS hF hβ ha0 ha1 0 w =
      gwIsoQR_cst hD hS hF hβ ha0 ha1 (gwIsoU_eta hD w (pt 2)) := by
  rw [gwIsoQRS_CstSc, IsScOperator.toScOperator_zero]
  rfl

end Cst

end GWMemoir
