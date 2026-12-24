import GWMemoir.G3D1
import GWMemoir.G3D2
import GWMemoir.G2F12

/-!
# The sign of a perturbation at the constant maps, in the model

2021 book, §6.6 and Theorem 15.4.1 (pp. 701-702: the orientation of the kernel of `(f - s)'(y)`);
memoir, Theorem 4.6 (p. 101: the natural orientation).

At a point `(τ, e)` of `{Re τ > 0} × Y`, `e` a constant map, the linearization of `(τ, w) ↦ D_τ w`
is `(δτ, δw) ↦ D_τ δw`.  Let `κ : S¹ × S¹ → ℝ` be smooth with positive mean value and
`μ : ℂ → E` real linear.  We consider

  `T_μ(δτ, δw) = D_τ δw - κ · μ(δτ)`.

* `g3dOp`: the operator `T_μ`; `g3dOp_surj`: it is onto if `μ` is; `g3dOp_ker`: its kernel is
  `{0} ⊕ E` if `μ` is injective.
* `g3dMu c d`: `δτ ↦ c (d δτ) e₀`; `g3dMuC c d`: `δτ ↦ c conj(d δτ) e₀`.
* `g3dT_mem`: `T_μ` belongs to `Lin(f, (τ, e))`.
* `g3d_orKer_cx`: for the complex orientation (`G2fCxV`) and `μ = g3dMu c d`, a complex linear map,
  the orientation of the kernel is the one of `(e₁, J e₁)`.
* **`g3d_orKer_conj`**: for `μ = g3dMuC c d` it is the opposite one.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology ComplexConjugate
open Set Function Filter Module Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongBundle Polyfold.StrongRetr
  Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Y Z : ScBanach} {R : Y 0 →ₗ[ℝ] (G1yaT → E)} {S : Z 0 →ₗ[ℝ] (G1yaT → E)}

/-! ## 1. The vectors `κ · v` -/

section Vec

variable (hZ : G2bRd Z 2 S) {κ : G1yaT → ℝ} (hκ : G2bSm κ)

include hκ in
lemma g3d_smul_sm (v : E) : G2bSm fun t => κ t • v :=
  hκ.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

include hZ hκ in
theorem g3dV_exists (m : ℕ) : ∃ c : E →ₗ[ℝ] Z m, ∀ v, S (Z.toBase m (c v)) = fun t => κ t • v := by
  choose f hf using fun v : E => hZ.ex m (fun t => κ t • v)
    (g2b_mem_of_smooth (g3d_smul_sm hκ v) _)
  exact ⟨{ toFun := f
           map_add' := fun x y => hZ.inj_lvl (by
             rw [map_add, map_add, hf, hf, hf]; exact funext fun t => smul_add _ _ _)
           map_smul' := fun a x => hZ.inj_lvl (by
             rw [map_smul, map_smul, hf, hf, RingHom.id_apply]
             exact funext fun t => smul_comm _ _ _) }, hf⟩

/-- **`v ↦ κ · v`** with values in the level `m`. -/
def g3dV (m : ℕ) : E →L[ℝ] Z m := LinearMap.toContinuousLinearMap (g3dV_exists hZ hκ m).choose

lemma g3dV_rd (m : ℕ) (v : E) : S (Z.toBase m (g3dV hZ hκ m v)) = fun t => κ t • v :=
  (g3dV_exists hZ hκ m).choose_spec v

lemma g3dV_rd0 (v : E) : S (g3dV hZ hκ 0 v) = fun t => κ t • v := g3dV_rd hZ hκ 0 v

lemma g3dV_toBase (m : ℕ) (v : E) : Z.toBase m (g3dV hZ hκ m v) = g3dV hZ hκ 0 v :=
  hZ.inj ((g3dV_rd hZ hκ m v).trans (g3dV_rd0 hZ hκ v).symm)

end Vec

/-! ## 2. The operators `T_μ` -/

section Op

variable (hY : G2bRd Y 3 R) (hZ : G2bRd Z 2 S) {κ : G1yaT → ℝ} (hκ : G2bSm κ)

/-- **`T_μ(δτ, δw) = D_τ δw - κ · μ(δτ)`.** -/
def g3dOp (J : E →L[ℝ] E) (τ : ℂ) (μ : ℂ →L[ℝ] E) : (parDom ℂ Y) 0 →L[ℝ] Z 0 :=
  g2fD0 hY hZ J τ -
    ((g3dV hZ hκ 0).comp μ).comp (ContinuousLinearMap.fst ℝ ℂ (Y 0))

variable (J : E →L[ℝ] E)

lemma g3dOp_apply (τ : ℂ) (μ : ℂ →L[ℝ] E) (v : (parDom ℂ Y) 0) :
    g3dOp hY hZ hκ J τ μ v = g2b_op hY hZ J τ 0 v.2 - g3dV hZ hκ 0 (μ v.1) := rfl

lemma g3d_mean_V (v : E) : g2b_mean (S (g3dV hZ hκ 0 v)) = (∫ t, κ t ∂g2b_haar) • v := by
  rw [g3dV_rd0, g2b_mean, integral_smul_const]

variable {J} (hJ : ∀ x, J (J x) = -x) {τ : ℂ} (hτ : 0 < τ.re) (hm : 0 < ∫ t, κ t ∂g2b_haar)

include hZ in
lemma g3d_rd_cont (z : Z 0) : Continuous (S z) := by
  have h := hZ.lvl 0 z
  rw [Z.toBase_zero] at h
  exact g1ya_Hk_continuous h

include hJ hτ hm in
/-- **`T_μ` is onto if `μ` is.** -/
theorem g3dOp_surj {μ : ℂ →L[ℝ] E} (hμ : Surjective μ) :
    Surjective (g3dOp hY hZ hκ J τ μ) := by
  intro z
  obtain ⟨a, ha⟩ := hμ (-((∫ t, κ t ∂g2b_haar)⁻¹ • g2b_mean (S z)))
  have h : z + g3dV hZ hκ 0 (μ a) ∈ range (g2b_op hY hZ J τ 0) := by
    rw [g2b_mem_range_iff hτ hY hZ J hJ, Z.toBase_zero, map_add]
    refine (g2b_mean_add (g3d_rd_cont hZ _) (g3d_rd_cont hZ _)).trans ?_
    rw [g3d_mean_V, ha, smul_neg, smul_inv_smul₀ hm.ne', add_neg_cancel]
  obtain ⟨y, hy⟩ := h
  exact ⟨(a, y), by rw [g3dOp_apply]; dsimp only; rw [hy, add_sub_cancel_right]⟩

include hJ hτ hm in
/-- **The kernel of `T_μ` is `{0} ⊕ E`**, `E` the constant maps, if `μ` is injective. -/
theorem g3dOp_ker {μ : ℂ →L[ℝ] E} (hμ : Injective μ) (v : (parDom ℂ Y) 0) :
    g3dOp hY hZ hκ J τ μ v = 0 ↔ v.1 = 0 ∧ ∃ e : E, v.2 = hY.cst 0 e := by
  rw [g3dOp_apply]
  constructor
  · intro h
    have h1 : g2b_op hY hZ J τ 0 v.2 = g3dV hZ hκ 0 (μ v.1) := sub_eq_zero.1 h
    have h2 := (g2b_mem_range_iff hτ hY hZ J hJ 0 _).1 ⟨v.2, h1⟩
    rw [Z.toBase_zero, g3d_mean_V] at h2
    have h3 : v.1 = 0 := hμ (((smul_eq_zero.1 h2).resolve_left hm.ne').trans (map_zero μ).symm)
    refine ⟨h3, ?_⟩
    rw [h3, map_zero, map_zero, g2b_op_eq_zero_iff hτ hY hZ J hJ] at h1
    obtain ⟨e, he⟩ := h1
    exact ⟨e, hY.inj_lvl (he.trans (hY.cst_rd 0 e).symm)⟩
  · rintro ⟨h1, e, h2⟩
    rw [h1, map_zero, map_zero, sub_zero, h2, g2b_op_eq_zero_iff hτ hY hZ J hJ]
    exact ⟨e, hY.cst_rd 0 e⟩

/-! ## 3. The two maps `δτ ↦ (d δτ) e₀` and `δτ ↦ conj(d δτ) e₀` -/

variable (J) in
/-- `z ↦ z e₀`. -/
def g3dM (e₀ : E) : ℂ →L[ℝ] E := Complex.reCLM.smulRight e₀ + Complex.imCLM.smulRight (J e₀)

lemma g3dM_apply (e₀ : E) (z : ℂ) : g3dM J e₀ z = g2d_mul J z e₀ := by
  rw [g2d_mul_apply]; rfl

/-- `a ↦ d a`. -/
def g3dMl (d : ℂ) : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) d

variable (J) in
/-- **`δτ ↦ c (d δτ) e₀`**, complex linear. -/
def g3dMu (e₀ : E) (c : ℝ) (d : ℂ) : ℂ →L[ℝ] E := c • (g3dM J e₀).comp (g3dMl d)

variable (J) in
/-- **`δτ ↦ c conj(d δτ) e₀`**, complex antilinear. -/
def g3dMuC (e₀ : E) (c : ℝ) (d : ℂ) : ℂ →L[ℝ] E :=
  c • ((g3dM J e₀).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)).comp (g3dMl d)

lemma g3dMu_apply (e₀ : E) (c : ℝ) (d a : ℂ) : g3dMu J e₀ c d a = c • g2d_mul J (d * a) e₀ :=
  congrArg (c • ·) (g3dM_apply e₀ _)

lemma g3dMuC_apply (e₀ : E) (c : ℝ) (d a : ℂ) :
    g3dMuC J e₀ c d a = c • g2d_mul J (conj (d * a)) e₀ :=
  congrArg (c • ·) (g3dM_apply e₀ _)

include hJ in
lemma g3d_sq_of : J.comp J = -ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext hJ

variable {e₀ : E} (he₀ : e₀ ≠ 0) {c : ℝ} (hc : c ≠ 0) {d : ℂ} (hd : d ≠ 0)

include hJ he₀ hc hd in
theorem g3dMu_inj : Injective (g3dMu J e₀ c d) := by
  refine (injective_iff_map_eq_zero _).2 fun a h => ?_
  rw [g3dMu_apply] at h
  exact (mul_eq_zero.1 (g3d_mul_eq_zero (g3d_sq_of hJ) he₀
    ((smul_eq_zero.1 h).resolve_left hc))).resolve_left hd

include hJ he₀ hc hd in
theorem g3dMuC_inj : Injective (g3dMuC J e₀ c d) := by
  refine (injective_iff_map_eq_zero _).2 fun a h => ?_
  rw [g3dMuC_apply] at h
  have h1 := g3d_mul_eq_zero (g3d_sq_of hJ) he₀ ((smul_eq_zero.1 h).resolve_left hc)
  exact (mul_eq_zero.1 ((map_eq_zero (starRingEnd ℂ)).1 h1)).resolve_left hd

theorem g3d_surj_of_inj (hE : finrank ℝ E = 2) {μ : ℂ →L[ℝ] E} (hμ : Injective μ) :
    Surjective μ :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (μ : ℂ →ₗ[ℝ] E))
    (Complex.finrank_real_complex.trans hE.symm)).1 hμ

end Op

/-! ## 4. The operators in the chart centred at `(τ, e)` -/

section Pt

variable (hY : G2bRd Y 3 R) (hZ : G2bRd Z 2 S) {J : E →L[ℝ] E} (hJ : ∀ x, J (J x) = -x)
  (u₀ : g2b_dom Y) {κ : G1yaT → ℝ} (hκ : G2bSm κ)

local notation "PB" => LocalBundle.basePolyfold (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
local notation "BB" => LocalBundle.bundle Z (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
local notation "SEC" => LocalBundle.sec (U := g2b_dom Y) (g2b_sec hY hZ J)

variable {x : g2b_dom Y} (he : (x : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth)

local notation "MD" => g2fMd hY hZ hJ u₀ he

/-- An operator which differs from `D₀` by an operator with values in all levels is in
`Lin(f, x)`. -/
theorem g3d_mem_lin (hf : (BB).IsScFredholmSection SEC)
    (hsec : (BB).HasScPlusSectionsThrough) (hs : x ∈ (PB).smoothSet) {e : E}
    (hx : R x.1.2 = fun _ => e) (N : ∀ m, (parDom ℂ Y) 0 →L[ℝ] Z m)
    (hN : ∀ m v, Z.toBase m (N m v) = N 0 v)
    {T : ↥(g2fPt (MD) hs).T →L[ℝ] ↥(g2fPt (MD) hs).K}
    (hT : ∀ v, (T v).1 = g2fD0 hY hZ J x.1.1 v.1 + N 0 v.1) :
    T ∈ (g2fPt (MD) hs).linSet SEC := by
  let A₀ : (parDom ℂ Y) 0 →L[ℝ] Z.shift 0 := N 1
  have hA : IsScOperator (E := parDom ℂ Y) (F := Z.shift) A₀ :=
    gwIsoQOS_isScOperator_of_lvl A₀ fun m x => by
      refine ⟨N (m + 1) ((parDom ℂ Y).toBase m x), Z.toBase_injective 1 ?_⟩
      refine (Z.shift_toBase m (N (m + 1) ((parDom ℂ Y).toBase m x))).symm.trans ?_
      exact (hN (m + 1) _).trans (hN 1 _).symm
  have hb : (MD).c.φ x ∈ ball ((MD).c.φ x) (MD).ρ := mem_ball_self (MD).ρ_pos
  refine p1ok_mem_linSet (g2fPt (MD) hs) hf hs hsec (D := A₀) hA fun v => ?_
  have h1 := p1ol_full_scDeriv (g2fPt (MD) hs) (MD).D.full hf.isScSmooth ((MD).D.deriv _ hb)
    (mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_ball.mem_nhds hb)
      (MD).D.principal))
  refine (hT v).trans (congrArg₂ (· + ·) ?_ (hN 1 v.1).symm)
  exact (g2fMd_deriv hY hZ hJ u₀ he hx v.1).trans
    (congrArg (fun A : (parDom ℂ Y) 0 →L[ℝ] Z 0 => A v.1) h1).symm

/-- **`T_μ` between `T_{(τ, e)}` and the fibre.** -/
def g3dT (hs : x ∈ (PB).smoothSet) (μ : ℂ →L[ℝ] E) : ↥(g2fPt (MD) hs).T →L[ℝ] ↥(g2fPt (MD) hs).K :=
  g2fDT (MD) hs (g3dOp hY hZ hκ J x.1.1 μ)

lemma g3dT_val (hs : x ∈ (PB).smoothSet) (μ : ℂ →L[ℝ] E) (v) :
    (g3dT hY hZ hJ u₀ hκ he hs μ v).1 = g3dOp hY hZ hκ J x.1.1 μ v.1 := rfl

theorem g3dT_mem (hf : (BB).IsScFredholmSection SEC) (hsec : (BB).HasScPlusSectionsThrough)
    (hs : x ∈ (PB).smoothSet) {e : E} (hx : R x.1.2 = fun _ => e) (μ : ℂ →L[ℝ] E) :
    g3dT hY hZ hJ u₀ hκ he hs μ ∈ (g2fPt (MD) hs).linSet SEC :=
  g3d_mem_lin hY hZ hJ u₀ he hf hsec hs hx
    (fun m => -((g3dV hZ hκ m).comp μ).comp (ContinuousLinearMap.fst ℝ ℂ (Y 0)))
    (fun m v => by
      change Z.toBase m (-(g3dV hZ hκ m (μ v.1))) = -(g3dV hZ hκ 0 (μ v.1))
      rw [map_neg, g3dV_toBase])
    fun v => sub_eq_add_neg _ _

lemma g3d_pT (hs : x ∈ (PB).smoothSet) (v : (parDom ℂ Y) 0) : v ∈ (g2fPt (MD) hs).T :=
  p1ol_full_pT (g2fPt (MD) hs) (MD).D.full v

lemma g3d_pK (hs : x ∈ (PB).smoothSet) (v : Z 0) : v ∈ (g2fPt (MD) hs).K :=
  p1ol_full_pK (g2fPt (MD) hs) (MD).D.full v

variable (hm : 0 < ∫ t, κ t ∂g2b_haar)

include hm in
theorem g3dT_surj (hs : x ∈ (PB).smoothSet) {μ : ℂ →L[ℝ] E} (hμ : Surjective μ) :
    Surjective (g3dT hY hZ hJ u₀ hκ he hs μ) := fun k => by
  obtain ⟨v, hv⟩ := g3dOp_surj hY hZ hκ hJ x.2 hm hμ k.1
  exact ⟨⟨v, g3d_pT hY hZ hJ u₀ he hs v⟩, Subtype.ext hv⟩

variable (Y) in
/-- The space `{0} ⊕ E`, `E` the constant maps. -/
def g3dN (hY : G2bRd Y 3 R) : Submodule ℝ ((parDom ℂ Y) 0) :=
  LinearMap.range ((0 : E →ₗ[ℝ] ℂ).prod (hY.cst 0) : E →ₗ[ℝ] ℂ × Y 0)

lemma g3dN_mem {v : (parDom ℂ Y) 0} : v ∈ g3dN Y hY ↔ v.1 = 0 ∧ ∃ e : E, v.2 = hY.cst 0 e := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨rfl, e, rfl⟩
  · rintro ⟨h1, e, h2⟩
    exact ⟨e, Prod.ext h1.symm h2.symm⟩

include hm in
/-- **The kernel of `T_μ` in the chart.** -/
theorem g3dT_ker (hs : x ∈ (PB).smoothSet) {μ : ℂ →L[ℝ] E} (hμ : Injective μ) :
    (LinearMap.ker (g3dT hY hZ hJ u₀ hκ he hs μ : ↥(g2fPt (MD) hs).T →ₗ[ℝ] ↥(g2fPt (MD) hs).K)).map
      ((g2fPt (MD) hs).T.subtypeL : ↥(g2fPt (MD) hs).T →ₗ[ℝ] (g2fPt (MD) hs).c.φ.model.E 0) =
        g3dN Y hY := by
  refine Submodule.ext fun v => Iff.trans ?_
    ((g3dOp_ker hY hZ hκ hJ x.2 hm hμ v).trans (g3dN_mem hY).symm)
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact congrArg Subtype.val (show g3dT hY hZ hJ u₀ hκ he hs μ w = 0 from hw)
  · intro hv
    exact ⟨⟨v, g3d_pT hY hZ hJ u₀ he hs v⟩, Subtype.ext hv, rfl⟩

/-! ## 5. The orientation of the kernel -/

/-- `e ↦ (0, e)`. -/
def g3dNi : E ≃ₗ[ℝ] g3dN Y hY :=
  LinearEquiv.ofInjective _ fun a b h => by
    have h1 : hY.cst 0 a = hY.cst 0 b := congrArg Prod.snd h
    have h2 := congrArg (fun y => R (Y.toBase 0 y) 0) h1
    simpa only [hY.cst_rd] using h2

lemma g3dNi_val (e : E) : (g3dNi hY e : (parDom ℂ Y) 0) = ((0 : ℂ), hY.cst 0 e) := rfl

lemma g3dN_finrank (hE : finrank ℝ E = 2) : 2 = finrank ℝ (g3dN Y hY) :=
  hE.symm.trans (g3dNi hY).finrank_eq

instance g3dN_fin : FiniteDimensional ℝ (g3dN Y hY) := (g3dNi hY).finiteDimensional

/-- **The frame `((0, e₁), (0, J e₁))`** of `{0} ⊕ E`. -/
def g3dFr (J : E →L[ℝ] E) (e₁ : E) : Fin 2 → g3dN Y hY := ![g3dNi hY e₁, g3dNi hY (J e₁)]

include hJ in
lemma g3d_li {e₁ : E} (h : e₁ ≠ 0) : LinearIndependent ℝ ![e₁, J e₁] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 : g2d_mul J ⟨a, b⟩ e₁ = 0 := by rw [g2d_mul_apply]; exact hab
  have h2 := g3d_mul_eq_zero (g3d_sq_of hJ) h h1
  exact ⟨congrArg Complex.re h2, congrArg Complex.im h2⟩

include hJ in
lemma g3dFr_li {e₁ : E} (h : e₁ ≠ 0) : LinearIndependent ℝ (g3dFr hY J e₁) := by
  have h1 := (g3d_li hJ h).map' (g3dNi hY).toLinearMap (g3dNi hY).ker
  have h2 : (g3dNi hY).toLinearMap ∘ ![e₁, J e₁] = g3dFr hY J e₁ := by
    funext k
    fin_cases k <;> rfl
  rw [← h2]
  exact h1

variable {e₀ : E} (he₀ : e₀ ≠ 0) {c : ℝ} (hc : c ≠ 0) {d : ℂ} (hd : d ≠ 0)

/-- **For `μ = g3dMu c d` the operator `T_μ` is complex linear.** -/
theorem g3dT_J (hs : x ∈ (PB).smoothSet) (e₀ : E) (c : ℝ) (d : ℂ) (v) :
    g3dT hY hZ hJ u₀ hκ he hs (g3dMu J e₀ c d) (g2fJT (MD) hs v) =
      g2fJK (MD) hs (g3dT hY hZ hJ u₀ hκ he hs (g3dMu J e₀ c d) v) := by
  refine Subtype.ext ?_
  have h1 : g2fD0 hY hZ J x.1.1 (Complex.I * v.1.1, g2fPost hY J 0 v.1.2) =
      g2fPost hZ J 0 (g2fD0 hY hZ J x.1.1 (v.1.1, v.1.2)) :=
    g2fD0_J hY hZ x.1.1 (Complex.I * v.1.1) v.1.2
  have h2 : g3dV hZ hκ 0 (g3dMu J e₀ c d (Complex.I * v.1.1)) =
      g2fPost hZ J 0 (g3dV hZ hκ 0 (g3dMu J e₀ c d v.1.1)) := by
    refine hZ.inj (funext fun t => ?_)
    rw [g2fPost_rd, g3dV_rd0, g3dV_rd0, g3dMu_apply, g3dMu_apply]
    simp only [map_smul]
    rw [show d * (Complex.I * v.1.1) = Complex.I * (d * v.1.1) by ring,
      g2d_mul_mul (g3d_sq_of hJ), g2d_mul_apply J Complex.I]
    simp
  change g2fD0 hY hZ J x.1.1 (Complex.I * v.1.1, g2fPost hY J 0 v.1.2) -
      g3dV hZ hκ 0 (g3dMu J e₀ c d (Complex.I * v.1.1)) =
    g2fPost hZ J 0 (g2fD0 hY hZ J x.1.1 (v.1.1, v.1.2) - g3dV hZ hκ 0 (g3dMu J e₀ c d v.1.1))
  rw [map_sub, h1, h2]

include he₀ hc hd in
/-- **The orientation of the kernel for the complex linear `μ = g3dMu c d`** is the one of
`((0, e₁), (0, J e₁))`. -/
theorem g3d_orKer_cx (hf : (BB).IsScFredholmSection SEC) (hsec : (BB).HasScPlusSectionsThrough)
    (hs : x ∈ (PB).smoothSet) {e : E} (hx : R x.1.2 = fun _ => e) (hE : finrank ℝ E = 2)
    {o : Orx SEC hf x hs} (ho : G2fCxV hY hZ hJ u₀ he hf hsec hs o hx) {e₁ : E} (he₁ : e₁ ≠ 0) :
    (g2fPt (MD) hs).orKer (toChartOr hf hs (MD).c (MD).hc (MD).mem o)
        (g3dT_mem hY hZ hJ u₀ hκ he hf hsec hs hx (g3dMu J e₀ c d))
        (g3dT_surj hY hZ hJ u₀ hκ he hm hs (g3d_surj_of_inj hE (g3dMu_inj hJ he₀ hc hd)))
        (g3dT_ker hY hZ hJ u₀ hκ he hm hs (g3dMu_inj hJ he₀ hc hd)) =
      rayOfNeZero ℝ (wedge (g3dFr hY J e₁) (g3dN_finrank hY hE))
        ((wedge_ne_zero_iff _).2 (g3dFr_li hY hJ he₁)) := by
  let N' : Submodule ℝ ((g2fPt (MD) hs).c.φ.model.E 0) := g3dN Y hY
  have hfin : FiniteDimensional ℝ N' := g3dN_fin hY
  have hDJ := g3dT_J hY hZ hJ u₀ hκ he hs e₀ c d
  have hmem := g3dT_mem hY hZ hJ u₀ hκ he hf hsec hs hx (g3dMu J e₀ c d)
  have hsu := g3dT_surj hY hZ hJ u₀ hκ he hm hs (g3d_surj_of_inj hE (g3dMu_inj hJ he₀ hc hd))
  have hk := g3dT_ker hY hZ hJ u₀ hκ he hm hs (g3dMu_inj hJ he₀ hc hd)
  have h1 := p1oh_value_of_value (g2fPt (MD) hs) hf (g2fJT_sq (MD) hs) (g2fJK_sq (MD) hs)
    (toChartOr hf hs (MD).c (MD).hc (MD).mem o) _ _ hmem hDJ ho
  have h0 : g3dOp hY hZ hκ J x.1.1 (g3dMu J e₀ c d) ((0 : ℂ), hY.cst 0 e₁) = 0 :=
    (g3dOp_ker hY hZ hκ hJ x.2 hm (g3dMu_inj hJ he₀ hc hd) _).2 ⟨rfl, e₁, rfl⟩
  let T := g3dT hY hZ hJ u₀ hκ he hs (g3dMu J e₀ c d)
  let c' : Fin 1 → LinearMap.ker (T : ↥(g2fPt (MD) hs).T →ₗ[ℝ] ↥(g2fPt (MD) hs).K) := fun _ =>
    ⟨⟨((0 : ℂ), hY.cst 0 e₁), g3d_pT hY hZ hJ u₀ he hs _⟩, Subtype.ext h0⟩
  let KJ := p1orcKerJ (JE := ((g2fJT (MD) hs : ↥(g2fPt (MD) hs).T →L[ℝ] ↥(g2fPt (MD) hs).T) :
      ↥(g2fPt (MD) hs).T →ₗ[ℝ] ↥(g2fPt (MD) hs).T))
    (JF := ((g2fJK (MD) hs : ↥(g2fPt (MD) hs).K →L[ℝ] ↥(g2fPt (MD) hs).K) :
      ↥(g2fPt (MD) hs).K →ₗ[ℝ] ↥(g2fPt (MD) hs).K))
    (T : ↥(g2fPt (MD) hs).T →ₗ[ℝ] ↥(g2fPt (MD) hs).K) hDJ
  let b : Fin (1 * 2) → N' := g3dFr hY J e₁
  have hpc : g2fPost hY J 0 (hY.cst 0 e₁) = hY.cst 0 (J e₁) := by
    refine hY.inj (funext fun t => ?_)
    have h2 := fun e => congrFun (hY.cst_rd 0 e) t
    simp only [Y.toBase_zero] at h2
    rw [g2fPost_rd, h2, h2]
  have hbc : ∀ k, (b k).1 =
      ((p1orcRe KJ c' k : LinearMap.ker (T : ↥(g2fPt (MD) hs).T →ₗ[ℝ] ↥(g2fPt (MD) hs).K)) :
        ↥(g2fPt (MD) hs).T).1 := by
    intro k
    fin_cases k
    · rfl
    · change ((0 : ℂ), hY.cst 0 (J e₁)) = (Complex.I * 0, g2fPost hY J 0 (hY.cst 0 e₁))
      rw [mul_zero, hpc]
  have hb : LinearIndependent ℝ b := g3dFr_li hY hJ he₁
  have hB : P1orcBasis KJ c' := by
    constructor
    · refine LinearIndependent.of_comp
        (((g2fPt (MD) hs).T.subtype).comp (Submodule.subtype _)) ?_
      have h3 := hb.map' N'.subtype (Submodule.ker_subtype _)
      have h4 : N'.subtype ∘ b = (((g2fPt (MD) hs).T.subtype).comp (Submodule.subtype _)) ∘
          p1orcRe KJ c' := funext hbc
      rw [← h4]
      exact h3
    · exact (g3dN_finrank hY hE).trans
        (kerEquivOfMap (N := N') T (g2fPt (MD) hs).T.subtypeL Subtype.val_injective
          hk).finrank_eq.symm
  exact (congrArg (surjRay hsu (g2fPt (MD) hs).T.subtypeL Subtype.val_injective hk) h1).trans
    (p1ok_surjRay_det (g2fJT_sq (MD) hs) (g2fJK_sq (MD) hs)
      ((g2fPt (MD) hs).isFredholm_of_mem_linSet hf _ hmem) hDJ hsu
      (g2fPt (MD) hs).T.subtypeL Subtype.val_injective (N := N') hk hB hb hbc (g3dN_finrank hY hE))

/-- The functional `δτ ↦ Im (d δτ)`. -/
def g3dAl (d : ℂ) : (parDom ℂ Y) 0 →L[ℝ] ℝ :=
  (Complex.imCLM.comp (g3dMl d)).comp (ContinuousLinearMap.fst ℝ ℂ (Y 0))

/-- The functional `δw ↦ ⟨e₁, δw(0)⟩ / |e₁|²`. -/
def g3dGa (e₁ : E) : (parDom ℂ Y) 0 →L[ℝ] ℝ :=
  ((‖e₁‖ ^ 2)⁻¹ • (innerSL ℝ e₁).comp (hY.ev 0 0)).comp (ContinuousLinearMap.snd ℝ ℂ (Y 0))

lemma g3dAl_apply (d : ℂ) (v : (parDom ℂ Y) 0) : g3dAl (Y := Y) d v = (d * v.1).im := rfl

lemma g3dGa_apply (e₁ : E) (v : (parDom ℂ Y) 0) :
    g3dGa hY e₁ v = (‖e₁‖ ^ 2)⁻¹ * inner ℝ e₁ (R v.2 0) := rfl

include he₀ hc hd in
/-- **The orientation of the kernel for `μ = g3dMuC c d`**, `δτ ↦ c conj(d δτ) e₀`, is opposite to
the one of `((0, e₁), (0, J e₁))`. -/
theorem g3d_orKer_conj (hf : (BB).IsScFredholmSection SEC) (hsec : (BB).HasScPlusSectionsThrough)
    (hs : x ∈ (PB).smoothSet) {e : E} (hx : R x.1.2 = fun _ => e) (hE : finrank ℝ E = 2)
    {o : Orx SEC hf x hs} (ho : G2fCxV hY hZ hJ u₀ he hf hsec hs o hx) {e₁ : E} (he₁ : e₁ ≠ 0) :
    (g2fPt (MD) hs).orKer (toChartOr hf hs (MD).c (MD).hc (MD).mem o)
        (g3dT_mem hY hZ hJ u₀ hκ he hf hsec hs hx (g3dMuC J e₀ c d))
        (g3dT_surj hY hZ hJ u₀ hκ he hm hs (g3d_surj_of_inj hE (g3dMuC_inj hJ he₀ hc hd)))
        (g3dT_ker hY hZ hJ u₀ hκ he hm hs (g3dMuC_inj hJ he₀ hc hd)) =
      -rayOfNeZero ℝ (wedge (g3dFr hY J e₁) (g3dN_finrank hY hE))
        ((wedge_ne_zero_iff _).2 (g3dFr_li hY hJ he₁)) := by
  refine Eq.trans ?_ (congrArg Neg.neg
    (g3d_orKer_cx hY hZ hJ u₀ hκ he hm he₀ hc hd hf hsec hs hx hE ho he₁))
  let N' : Submodule ℝ ((g2fPt (MD) hs).c.φ.model.E 0) := g3dN Y hY
  have hfin : FiniteDimensional ℝ N' := g3dN_fin hY
  let P := (g2fPt (MD) hs).T
  let v₀ : (parDom ℂ Y) 0 := (Complex.I / d, 0)
  let p : ↥P := ⟨v₀, g3d_pT hY hZ hJ u₀ he hs v₀⟩
  let ek : ↥P := ⟨((0 : ℂ), hY.cst 0 e₁), g3d_pT hY hZ hJ u₀ he hs _⟩
  let α : ↥P →L[ℝ] ℝ := (g3dAl d).comp P.subtypeL
  let γ : ↥P →L[ℝ] ℝ := (g3dGa hY e₁).comp P.subtypeL
  have hdd : d * (Complex.I / d) = Complex.I := mul_div_cancel₀ _ hd
  have hαp : α p = 1 := by
    change (d * (Complex.I / d)).im = 1
    rw [hdd, Complex.I_im]
  have hαe : α ek = 0 := by
    change (d * 0).im = 0
    rw [mul_zero, Complex.zero_im]
  have hγp : γ p = 0 := by
    change (‖e₁‖ ^ 2)⁻¹ * inner ℝ e₁ (R 0 0) = 0
    rw [map_zero, Pi.zero_apply, inner_zero_right, mul_zero]
  have hγe : γ ek = 1 := by
    change (‖e₁‖ ^ 2)⁻¹ * inner ℝ e₁ (R (hY.cst 0 e₁) 0) = 1
    have h2 := congrFun (hY.cst_rd 0 e₁) 0
    rw [Y.toBase_zero] at h2
    rw [h2, real_inner_self_eq_norm_sq]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 he₁))
  have hkc : ∀ v : ↥P, g3dT hY hZ hJ u₀ hκ he hs (g3dMu J e₀ c d) v = 0 →
      v.1.1 = 0 ∧ ∃ e : E, v.1.2 = hY.cst 0 e := fun v hv =>
    (g3dOp_ker hY hZ hκ hJ x.2 hm (g3dMu_inj hJ he₀ hc hd) v.1).1 (congrArg Subtype.val hv)
  -- the value of `T₀` at `p`
  let q₀ : Z 0 := (g3dT hY hZ hJ u₀ hκ he hs (g3dMu J e₀ c d) p).1
  have hp0 : q₀ = -g3dV hZ hκ 0 (c • J e₀) := by
    change g2b_op hY hZ J x.1.1 0 0 - g3dV hZ hκ 0 (g3dMu J e₀ c d (Complex.I / d)) = _
    rw [map_zero, zero_sub, g3dMu_apply, hdd, g2d_mul_apply]
    simp
  have hek : g3dT hY hZ hJ u₀ hκ he hs (g3dMu J e₀ c d) ek = 0 :=
    Subtype.ext ((g3dOp_ker hY hZ hκ hJ x.2 hm (g3dMu_inj hJ he₀ hc hd)
      ((0 : ℂ), hY.cst 0 e₁)).2 ⟨rfl, e₁, rfl⟩)
  refine g3d_surjRay_refl (N := N') hαp hαe hγp hγe
    (toChartOr hf hs (MD).c (MD).hc (MD).mem o)
    (g3dT_mem hY hZ hJ u₀ hκ he hf hsec hs hx (g3dMu J e₀ c d))
    (g3dT_mem hY hZ hJ u₀ hκ he hf hsec hs hx (g3dMuC J e₀ c d))
    (g3dT_surj hY hZ hJ u₀ hκ he hm hs (g3d_surj_of_inj hE (g3dMu_inj hJ he₀ hc hd)))
    (g3dT_surj hY hZ hJ u₀ hκ he hm hs (g3d_surj_of_inj hE (g3dMuC_inj hJ he₀ hc hd)))
    hek (fun v hv => ?_) (fun a b => ?_) (fun v => ?_) _ _ _ _
  · change (d * v.1.1).im = 0
    rw [(hkc v hv).1, mul_zero, Complex.zero_im]
  · let Φ : (parDom ℂ Y) 0 →L[ℝ] ℝ := a • g3dAl d + b • g3dGa hY e₁
    refine g3d_mem_lin hY hZ hJ u₀ he hf hsec hs hx
      (fun m => -((g3dV hZ hκ m).comp (g3dMu J e₀ c d)).comp (ContinuousLinearMap.fst ℝ ℂ (Y 0)) +
        Φ.smulRight (-g3dV hZ hκ m (c • J e₀)))
      (fun m v => ?_) fun v => ?_
    · change Z.toBase m (-(g3dV hZ hκ m (g3dMu J e₀ c d v.1)) +
        Φ v • -g3dV hZ hκ m (c • J e₀)) =
        -(g3dV hZ hκ 0 (g3dMu J e₀ c d v.1)) +
          Φ v • -g3dV hZ hκ 0 (c • J e₀)
      rw [map_add, map_neg, map_smul, map_neg, g3dV_toBase, g3dV_toBase]
    · change (g2fD0 hY hZ J x.1.1 v.1 - g3dV hZ hκ 0 (g3dMu J e₀ c d v.1.1)) +
        Φ v.1 •
          q₀ =
        g2fD0 hY hZ J x.1.1 v.1 + (-(g3dV hZ hκ 0 (g3dMu J e₀ c d v.1.1)) +
          Φ v.1 • -g3dV hZ hκ 0 (c • J e₀))
      rw [hp0]; abel
  · refine Subtype.ext ?_
    change g2fD0 hY hZ J x.1.1 v.1 - g3dV hZ hκ 0 (g3dMuC J e₀ c d v.1.1) =
      (g2fD0 hY hZ J x.1.1 v.1 - g3dV hZ hκ 0 (g3dMu J e₀ c d v.1.1)) -
        (2 * (d * v.1.1).im) • q₀
    rw [hp0, smul_neg, sub_neg_eq_add, ← map_smul, sub_add, ← map_sub]
    refine congrArg (fun u => _ - g3dV hZ hκ 0 u) ?_
    rw [g3dMuC_apply, g3dMu_apply, g2d_mul_apply, g2d_mul_apply, Complex.conj_re, Complex.conj_im]
    module

end Pt

end GWMemoir
