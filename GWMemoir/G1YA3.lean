import GWMemoir.G1YA2
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The action of `SL₂(ℤ)`, and of the diffeomorphisms of `S¹ × S¹`, on the sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 61–70), at the
self-node of `sphereNode`, for the constant map into `Q = E`.

An isomorphism between two tori `ℂ / (iℤ + τℤ)`, `ℂ / (iℤ + τ'ℤ)` with one marked point is, in
the coordinates `S¹ × S¹`, a matrix `A ∈ SL₂(ℤ)`.  On the sections, read in a fixed core fibre
`K_a` through `v ↦ ⊕_a η_v`, it acts by the sc-operator `P_A` with
`⊕_a η_{P_A v} = (⊕_a η_v) ∘ A` (`GWMemoir.G1YA2`).

* `g1ya_sl A`: the map `(x, y) ↦ A (x, y)` of `S¹ × S¹`; `g1ya_sl_mul`, `g1ya_sl_one`,
  `g1ya_sl_neg_one`, **`g1ya_sl_loc`**.
* **`g1ya_slOp`**: the sc-operators `P_{A⁻¹}`, `⊕_a η_{P_{A⁻¹} v} = (⊕_a η_v) ∘ A⁻¹`;
  **`g1ya_slOp_mul`**: multiplicative in `A`; `g1ya_slOp_one_of_mem`: `1` acts by the identity on
  `K_a`; **`g1ya_slOp_neg_one`**: on `K_a`, `-1` acts by the reflection `R` (`gwIso_actG`).
* **`g1ya_slK`**, `g1ya_slK_mul`, `g1ya_slK_one`: the same as sc-isomorphisms of the sc-Banach
  space `K_a`.
* **`g1ya_loc_diffeo`**: every diffeomorphism of the surfaces `T_P` (`S¹ × S¹` with its smooth
  structure) is a smooth local diffeomorphism in the sense of `G1yaLoc`; so
  **`g1ya_diffeoK`**: it acts on `K_a` by an sc-isomorphism.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. `SL₂(ℤ)` on `S¹ × S¹` -/

section SL

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- **The linear map `(x, y) ↦ A (x, y)` of `S¹ × S¹`**. -/
def g1ya_sl (A : SL2) (t : G1yaT) : G1yaT :=
  (A.1 0 0 • t.1 + A.1 0 1 • t.2, A.1 1 0 • t.1 + A.1 1 1 • t.2)

/-- The linear map of `ℝ²` over it. -/
def g1ya_slR (A : SL2) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((A.1 0 0 : ℝ) * p.1 + (A.1 0 1 : ℝ) * p.2, (A.1 1 0 : ℝ) * p.1 + (A.1 1 1 : ℝ) * p.2)

lemma g1ya_sl_mk (A : SL2) (p : ℝ × ℝ) : g1ya_sl A (g1ya_mk p) = g1ya_mk (g1ya_slR A p) := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [g1ya_sl, g1ya_mk, g1ya_slR, AddCircle.coe_add]
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul]

lemma g1ya_slR_mul (A B : SL2) (p : ℝ × ℝ) :
    g1ya_slR (A * B) p = g1ya_slR A (g1ya_slR B p) := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [g1ya_slR, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    ring

lemma g1ya_slR_one (p : ℝ × ℝ) : g1ya_slR 1 p = p := by
  simp [g1ya_slR]

theorem g1ya_sl_mul (A B : SL2) (t : G1yaT) : g1ya_sl (A * B) t = g1ya_sl A (g1ya_sl B t) := by
  obtain ⟨p, rfl⟩ := g1ya_mk_surjective t
  rw [g1ya_sl_mk, g1ya_sl_mk, g1ya_sl_mk, g1ya_slR_mul]

theorem g1ya_sl_one (t : G1yaT) : g1ya_sl 1 t = t := by
  obtain ⟨p, rfl⟩ := g1ya_mk_surjective t
  rw [g1ya_sl_mk, g1ya_slR_one]

theorem g1ya_sl_neg_one (t : G1yaT) : g1ya_sl (-1) t = -t := by
  refine Prod.ext ?_ ?_ <;> simp [g1ya_sl]

lemma g1ya_contDiff_slR (A : SL2) : ContDiff ℝ ∞ (g1ya_slR A) := by
  unfold g1ya_slR
  fun_prop

/-- **The linear maps `A` are smooth local diffeomorphisms.** -/
theorem g1ya_sl_loc (A : SL2) : G1yaLoc (g1ya_sl A) :=
  g1ya_loc_of_lift (g1ya_contDiff_slR A) (g1ya_contDiff_slR A⁻¹)
    (fun q => by rw [← g1ya_slR_mul, inv_mul_cancel, g1ya_slR_one]) (g1ya_sl_mk A)

end SL

/-! ## 2. The sc-operators -/

section Op

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}
  (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF)

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ
local notation "SE" => sectionSc A δ h0 hmono hD
local notation "GG" => g1ya_G hD β ha0 (gwIsoKP_a1_half hF ha1)
local notation "ACT" => gwIso_actG A S δ h0 hmono

/-- **The action of `M ∈ SL₂(ℤ)` on the sections**: the sc-operator of `H^{3,δ₀}_c`, with values
in `K_a`, with `⊕_a η_{M v} = (⊕_a η_v) ∘ M⁻¹`. -/
def g1ya_slOp (M : SL2) : ScOperator SE SE :=
  g1ya_op S j hD hS hF hδ0 hβ ha0 ha1 ha0 ha1 (g1ya_sl_loc M⁻¹)

local notation "LL" => g1ya_slOp S j hD hS hF hδ0 hβ ha0 ha1

theorem g1ya_slOp_proj (M : SL2) (v : SE 0) :
    gwIsoLS_proj S j hβ hF hD a (LL M 0 v) = LL M 0 v :=
  g1ya_op_proj S j hD hS hF hδ0 hβ ha0 ha1 ha0 ha1 _ v

/-- **`⊕_a η_{M v} = (⊕_a η_v) ∘ M⁻¹`.** -/
theorem g1ya_slOp_G (M : SL2) (v : SE 0) : GG (LL M 0 v) = GG v ∘ g1ya_sl M⁻¹ :=
  g1ya_op_G S j hD hS hF hδ0 hβ ha0 ha1 ha0 ha1 _ v

/-- **The action is multiplicative.** -/
theorem g1ya_slOp_mul (M N : SL2) : LL (M * N) = (LL M).comp (LL N) := by
  refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
  refine (g1ya_op_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 ha0 ha1 _ _ _).2 ⟨?_, ?_⟩
  · exact g1ya_slOp_proj S j hD hS hF hδ0 hβ ha0 ha1 M _
  · rw [ScOperator.comp_apply, g1ya_slOp_G, g1ya_slOp_G]
    funext t
    change GG v (g1ya_sl N⁻¹ (g1ya_sl M⁻¹ t)) = GG v (g1ya_sl (M * N)⁻¹ t)
    rw [mul_inv_rev, g1ya_sl_mul]

/-- `1` acts by the identity on `K_a`. -/
theorem g1ya_slOp_one_of_mem {v : SE 0} (hv : gwIsoLS_proj S j hβ hF hD a v = v) :
    LL 1 0 v = v :=
  g1ya_op_id_of_mem S j hD hS hF hδ0 hβ ha0 ha1 _
    (fun t => by rw [inv_one, g1ya_sl_one]) hv

/-- The coordinates of `S_a` carry `R_a` to `t ↦ -t`. -/
lemma g1ya_e_symm_neg {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (t : G1yaT) :
    gwIsoT_Rsa a ((g1ya_e ha0 ha).symm t) = (g1ya_e ha0 ha).symm (-t) := by
  rw [Equiv.eq_symm_apply]
  have h := gwIsoT_Phi_Rsa ha0 ha ((g1ya_e ha0 ha).symm t)
  have e : gwIsoT_Phi a ((g1ya_e ha0 ha).symm t) = t := (g1ya_e ha0 ha).apply_symm_apply t
  exact h.trans (congrArg Neg.neg e)

include hβ in
/-- **`⊕_a η_{R v} = (⊕_a η_v) ∘ (-1)`** for the reflection `R` of `H^{3,δ₀}_c`. -/
theorem g1ya_G_act (hlt : ‖a‖ < 1 / 2) (v : SE 0) (t : G1yaT) :
    g1ya_G hD β ha0 hlt (ACT (Multiplicative.ofAdd 1) 0 v) t = g1ya_G hD β ha0 hlt v (-t) := by
  have h := gwIsoG_obj_act S hD hβ ha0 hlt (Multiplicative.ofAdd 1) v ((g1ya_e ha0 hlt).symm t)
  refine h.trans ?_
  refine congrArg (gwIsoG_u β a (gwIsoU_eta hD v)) ?_
  exact (gwIsoG_dIso_of_one ha0 hlt rfl _).trans (g1ya_e_symm_neg ha0 hlt t)

/-- **On `K_a`, `-1` acts by the reflection `R`.** -/
theorem g1ya_slOp_neg_one {v : SE 0} (hv : gwIsoLS_proj S j hβ hF hD a v = v) :
    LL (-1) 0 v = ACT (Multiplicative.ofAdd 1) 0 v := by
  refine (g1ya_op_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 ha0 ha1 _ _ _).2 ⟨?_, ?_⟩
  · exact (gwIsoLS_actG_proj S j hβ hF hD _ a v).trans (congrArg _ hv)
  · funext t
    have e : ((-1 : SL2))⁻¹ = -1 := by rw [inv_neg, inv_one]
    rw [g1ya_G_act S hD hβ ha0, comp_apply, e, g1ya_sl_neg_one]

/-! ## 3. The sc-isomorphisms of `K_a` -/

/-- **`M ∈ SL₂(ℤ)` as an sc-isomorphism of `K_a`.** -/
def g1ya_slK (M : SL2) :
    ScIso (g1ya_K S j hD hS hF hδ0 hβ ha0 ha1) (g1ya_K S j hD hS hF hδ0 hβ ha0 ha1) :=
  g1ya_iso S j hD hS hF hδ0 hβ ha0 ha1 ha0 ha1 (g1ya_sl_loc M⁻¹) (g1ya_sl_loc M)
    (fun t => by rw [← g1ya_sl_mul, inv_mul_cancel, g1ya_sl_one])
    fun t => by rw [← g1ya_sl_mul, mul_inv_cancel, g1ya_sl_one]

local notation "KK" => g1ya_K S j hD hS hF hδ0 hβ ha0 ha1
local notation "LK" => g1ya_slK S j hD hS hF hδ0 hβ ha0 ha1

lemma g1ya_slK_coe (M : SL2) (m : ℕ) (x : KK m) : (LK M m x).1 = LL M m x.1 := rfl

theorem g1ya_slK_mul (M N : SL2) (m : ℕ) (x : KK m) : LK (M * N) m x = LK M m (LK N m x) := by
  refine Subtype.ext ?_
  rw [g1ya_slK_coe, g1ya_slOp_mul]
  rfl

theorem g1ya_slK_one (m : ℕ) (x : KK m) : LK 1 m x = x := by
  refine Subtype.ext ((sectionSc A δ h0 hmono hD).toBase_injective m ?_)
  rw [g1ya_slK_coe, ScOperator.toBase_comm]
  exact g1ya_slOp_one_of_mem S j hD hS hF hδ0 hβ ha0 ha1
    ((gwIsoIC_mem_fib S j hD hF hβ _).1 x.2)

end Op

/-! ## 4. All diffeomorphisms of `S¹ × S¹` -/

section Diffeo

variable (P : GwIsoTP)

/-- The covering `ℝ² → T_P`. -/
def g1ya_mkP (q : ℝ × ℝ) : GwIsoTor P := g1ya_mk q

/-- The covering `ℝ² → T_P` is smooth. -/
lemma g1ya_contMDiff_mk (p : ℝ × ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (g1ya_mkP P) p := by
  set x : GwIsoTor P := g1ya_mkP P p
  set k : ℂ := gwIsoT_lift P x - g1ya_uvi P p
  have hpi : ∀ q, g1ya_mkP P q = gwIsoT_pi P (g1ya_uvi P q) := fun q =>
    (congrArg (g1ya_mkP P) (g1ya_uv_uvi P q)).symm
  have hk : gwIsoT_pi P k = 0 := by
    rw [map_sub, gwIsoT_pi_lift, ← hpi, sub_self]
  have e : (g1ya_mkP P) =
      (chartAt E2 x).symm ∘ fun q => gwIsoT_E (g1ya_uvi P q + k) := by
    funext q
    change _ = (gwIsoT_chart P x).symm (gwIsoT_E (g1ya_uvi P q + k))
    rw [gwIsoT_chart_symm_apply, LinearIsometryEquiv.symm_apply_apply, map_add, hk, add_zero, hpi]
  rw [e]
  have h1 : ContDiff ℝ ∞ fun q => gwIsoT_E (g1ya_uvi P q + k) :=
    gwIsoT_E.toContinuousLinearEquiv.contDiff.comp ((g1ya_contDiff_uvi P).add contDiff_const)
  have hmem : gwIsoT_E (g1ya_uvi P p + k) ∈ (chartAt E2 x).target := by
    refine (gwIsoT_chart_target P x _).2 ?_
    rw [LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
    exact gwIsoT_lift_mem P x
  exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (n := ∞) (x := x)).contMDiffAt
    ((chartAt E2 x).open_target.mem_nhds hmem)).comp p h1.contMDiff.contMDiffAt

/-- The coordinates in `ℝ²` of the chart of `T_P` at `x`. -/
def g1ya_co (x : GwIsoTor P) (y : GwIsoTor P) : ℝ × ℝ :=
  gwIsoT_uv P (gwIsoT_E.symm (gwIsoT_chart P x y))

lemma g1ya_mk_co {x y : GwIsoTor P} (hy : y ∈ (gwIsoT_chart P x).source) :
    g1ya_mkP P (g1ya_co P x y) = y := (gwIsoT_chart_spec P x y hy).2

lemma g1ya_contMDiffAt_co {x y : GwIsoTor P} (hy : y ∈ (gwIsoT_chart P x).source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ (g1ya_co P x) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (gwIsoT_chart P x) y :=
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (n := ∞) (x := x)).contMDiffAt
      ((chartAt E2 x).open_source.mem_nhds hy)
  have h2 : ContDiff ℝ ∞ fun w => gwIsoT_uv P (gwIsoT_E.symm w) :=
    (g1ya_contDiff_uv P).comp gwIsoT_E.symm.toContinuousLinearEquiv.contDiff
  exact h2.contMDiff.contMDiffAt.comp y h1

/-- Near `p` the chart at the point over `p` is a translation on the lifts. -/
lemma g1ya_co_mk (p : ℝ × ℝ) :
    ∃ c : ℝ × ℝ, ∀ᶠ q in 𝓝 p, g1ya_co P (g1ya_mkP P p) (g1ya_mkP P q) = q + c := by
  set x : GwIsoTor P := g1ya_mkP P p
  set k : ℂ := gwIsoT_lift P x - g1ya_uvi P p
  have hpi : ∀ q, g1ya_mkP P q = gwIsoT_pi P (g1ya_uvi P q) := fun q =>
    (congrArg (g1ya_mkP P) (g1ya_uv_uvi P q)).symm
  have hk : gwIsoT_pi P k = 0 := by
    rw [map_sub, gwIsoT_pi_lift, ← hpi, sub_self]
  refine ⟨gwIsoT_uv P k, ?_⟩
  have hc : Continuous fun q => g1ya_uvi P q + k :=
    (g1ya_contDiff_uvi P).continuous.add continuous_const
  have hB : ∀ᶠ q in 𝓝 p, g1ya_uvi P q + k ∈ gwIsoT_B P x := by
    refine hc.continuousAt.eventually (Metric.isOpen_ball.mem_nhds ?_)
    change g1ya_uvi P p + k ∈ _
    rw [add_sub_cancel]
    exact gwIsoT_lift_mem P x
  filter_upwards [hB] with q hq
  have hq' : gwIsoT_pi P (g1ya_uvi P q + k) = g1ya_mkP P q := by rw [map_add, hk, add_zero, hpi]
  have hs : g1ya_mkP P q ∈ (gwIsoT_chart P x).source := by
    rw [gwIsoT_chart_source]
    exact ⟨_, hq, hq'⟩
  obtain ⟨h1, h2⟩ := gwIsoT_chart_spec P x _ hs
  have h3 : gwIsoT_E.symm (gwIsoT_chart P x (g1ya_mkP P q)) = g1ya_uvi P q + k :=
    gwIsoT_eq_of_close P (h2.trans hq'.symm) (by linarith [gwIsoT_close P h1 hq])
  change gwIsoT_uv P (gwIsoT_E.symm (gwIsoT_chart P x (g1ya_mkP P q))) = _
  rw [h3]
  have hadd : gwIsoT_uv P (g1ya_uvi P q + k) = gwIsoT_uv P (g1ya_uvi P q) + gwIsoT_uv P k := by
    refine Prod.ext ?_ ?_ <;> (simp [gwIsoT_uv, add_div]; try ring)
  rw [hadd, g1ya_uv_uvi]

/-- **Every diffeomorphism of the surfaces `T_P`, `T_{P'}` is a smooth local diffeomorphism of
`S¹ × S¹`** in the sense of `G1yaLoc`. -/
theorem g1ya_loc_diffeo {P' : GwIsoTP}
    (D : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GwIsoTor P) (GwIsoTor P') ∞) :
    G1yaLoc (fun t => D t) := fun p => by
  set x : GwIsoTor P := g1ya_mkP P p
  obtain ⟨c, hc⟩ := g1ya_co_mk P p
  have hmk : Continuous (g1ya_mkP P) := g1ya_mk_continuous
  refine ⟨fun q => g1ya_co P' (D x) (D (g1ya_mkP P q)),
    fun r => g1ya_co P x (D.symm (g1ya_mkP P' r)) - c, ?_⟩
  have h1 : ∀ᶠ q in 𝓝 p, D (g1ya_mkP P q) ∈ (gwIsoT_chart P' (D x)).source :=
    (D.continuous.comp hmk).continuousAt.eventually
      ((gwIsoT_chart P' (D x)).open_source.mem_nhds (gwIsoT_mem_chart_source P' (D x)))
  have h2 : ∀ᶠ q in 𝓝 p, g1ya_mkP P q ∈ (gwIsoT_chart P x).source :=
    hmk.continuousAt.eventually
      ((gwIsoT_chart P x).open_source.mem_nhds (gwIsoT_mem_chart_source P x))
  filter_upwards [h1, h2, hc] with q hq hq2 hqc
  have hval : g1ya_mkP P' (g1ya_co P' (D x) (D (g1ya_mkP P q))) = D (g1ya_mkP P q) :=
    g1ya_mk_co P' hq
  have hinv : D.symm (g1ya_mkP P' (g1ya_co P' (D x) (D (g1ya_mkP P q)))) =
      g1ya_mkP P q := by
    rw [hval, D.symm_apply_apply]
  refine ⟨?_, ?_, ?_, hval.symm⟩
  · exact ((g1ya_contMDiffAt_co P' hq).comp q
      ((D.contMDiff _).comp q (g1ya_contMDiff_mk P q))).contDiffAt
  · rw [hinv, hqc, add_sub_cancel_right]
  · set r := g1ya_co P' (D x) (D (g1ya_mkP P q))
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun r => g1ya_co P x (D.symm (g1ya_mkP P' r))) r := by
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) r (g := g1ya_co P x)
        (f := fun r => D.symm (g1ya_mkP P' r)) ?_
        ((D.symm.contMDiff _).comp r (g1ya_contMDiff_mk P' r))
      refine g1ya_contMDiffAt_co P ?_
      rw [hinv]
      exact hq2
    exact (h3.contDiffAt.differentiableAt (by simp)).sub_const c

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}
  (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF)

/-- **A diffeomorphism `D` of `S¹ × S¹` as an sc-isomorphism of `K_a`**, `v ↦ P_D v` with
`⊕_a η_{P_D v} = (⊕_a η_v) ∘ D`. -/
def g1ya_diffeoK {P' : GwIsoTP}
    (D : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GwIsoTor P) (GwIsoTor P') ∞) :
    ScIso (g1ya_K S j hD hS hF hδ0 hβ ha0 ha1) (g1ya_K S j hD hS hF hδ0 hβ ha0 ha1) :=
  g1ya_iso S j hD hS hF hδ0 hβ ha0 ha1 ha0 ha1 (g1ya_loc_diffeo P D) (g1ya_loc_diffeo P' D.symm)
    D.apply_symm_apply D.symm_apply_apply

theorem g1ya_diffeoK_G {P' : GwIsoTP}
    (D : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GwIsoTor P) (GwIsoTor P') ∞)
    (x : (g1ya_K S j hD hS hF hδ0 hβ ha0 ha1) 0) (t : G1yaT) :
    g1ya_G hD β ha0 (gwIsoKP_a1_half hF ha1)
        (g1ya_diffeoK P S j hD hS hF hδ0 hβ ha0 ha1 D 0 x).1 t =
      g1ya_G hD β ha0 (gwIsoKP_a1_half hF ha1) x.1 (D t) :=
  congrFun (g1ya_op_G S j hD hS hF hδ0 hβ ha0 ha1 ha0 ha1 (g1ya_loc_diffeo P D) x.1) t

end Diffeo

end GWMemoir
