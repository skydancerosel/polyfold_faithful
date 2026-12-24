import GWMemoir.G2B2
import GWMemoir.GwIsoQOutSc
import GWMemoir.NTPatchAbs

/-!
# The operator `∂̄_J` on sc-spaces of maps `S¹ × S¹ → E`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 and §4.1, for the torus
of shape `τ`, `Re τ > 0`.

* **`G2bRd Y r R`**: the sc-Banach space `Y` is the space of maps `S¹ × S¹ → E` with levels
  `H^{r+m}`, through the linear injective reading `R`, whose values at the points are continuous
  on `Y_0`.  This is the form in which the core fibre `K_c` (`r = 3`) and the space `X_c` of forms
  (`r = 2`) occur.
* **`G2bRd.exists_op`**: a linear map between such spaces, given on the readings, with values of
  class `H^{q+m}` on level `m` and continuous in every point, is an sc-operator.
* `G2bRd.D_cont`: for `r ≥ 3` the derivatives at the points are continuous on `Y_0`.
* **`g2b_op hY hZ J τ`**: the sc-operator `D_τ : Y → Z`, `r = 3`, `q = 2`, whose reading is
  `g2b_dbar τ J` of the reading; `g2b_op_lvl`: on every level it is a combination of three fixed
  operators with coefficients smooth in `τ`.
* **`g2b_op_isScSmooth`**: `(p, w) ↦ D_{τ₀+p} w` is sc-smooth on the open sets where
  `Re (τ₀ + p) > 0`; on every level it is of class `C^∞`.
* `g2b_op_continuousAt`: `τ ↦ D_τ` is norm continuous on every level.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Y` is the space of maps `S¹ × S¹ → E` with levels `H^{r+m}`**, read through `R`. -/
structure G2bRd (Y : ScBanach) (r : ℕ) (R : Y 0 →ₗ[ℝ] (G1yaT → E)) : Prop where
  inj : Injective R
  cont : ∀ t, Continuous fun y => R y t
  lvl : ∀ m (y : Y m), R (Y.toBase m y) ∈ g1ya_Hk E (r + m)
  ex : ∀ m f, f ∈ g1ya_Hk E (r + m) → ∃ y : Y m, R (Y.toBase m y) = f

namespace G2bRd

variable {Y Z : ScBanach} {r q : ℕ} {R : Y 0 →ₗ[ℝ] (G1yaT → E)} {S : Z 0 →ₗ[ℝ] (G1yaT → E)}
  (hY : G2bRd Y r R) (hZ : G2bRd Z q S)

include hY in
lemma inj_lvl {m : ℕ} {y y' : Y m} (h : R (Y.toBase m y) = R (Y.toBase m y')) : y = y' :=
  Y.toBase_injective m (hY.inj h)

include hY in
lemma cont_lvl (m : ℕ) (t : G1yaT) : Continuous fun y : Y m => R (Y.toBase m y) t :=
  (hY.cont t).comp (Y.toBase m).continuous

/-- The value at `t` on level `m`, as a bounded operator. -/
def ev (m : ℕ) (t : G1yaT) : Y m →L[ℝ] E :=
  ⟨(LinearMap.proj t).comp (R.comp (Y.toBase m : Y m →ₗ[ℝ] Y 0)), hY.cont_lvl m t⟩

lemma ev_apply (m : ℕ) (t : G1yaT) (y : Y m) : hY.ev m t y = R (Y.toBase m y) t := rfl

include hY hZ in
/-- **sc-operators from their readings.** -/
theorem exists_op (T : Y 0 →ₗ[ℝ] (G1yaT → E))
    (hT : ∀ m (y : Y m), T (Y.toBase m y) ∈ g1ya_Hk E (q + m))
    (hTc : ∀ t, Continuous fun y => T y t) :
    ∃ O : ScOperator Y Z, ∀ y, S (O 0 y) = T y := by
  choose f hf using fun y : Y 0 => hZ.ex 0 (T y) (hT 0 y)
  have hf : ∀ y, S (f y) = T y := hf
  let L : Y 0 →ₗ[ℝ] Z 0 :=
    { toFun := f
      map_add' := fun x y => hZ.inj (by rw [map_add, hf, hf, hf, map_add])
      map_smul' := fun c x => hZ.inj (by rw [map_smul, hf, hf, map_smul, RingHom.id_apply]) }
  have hLc : Continuous L := gwIsoQ_continuous_of_sep (hZ.ev 0)
    (fun y y' h => hZ.inj (funext fun t => h t)) L fun t => by
      have : (fun y => hZ.ev 0 t (L y)) = fun y => T y t := funext fun y => congrFun (hf y) t
      rw [this]; exact hTc t
  let T₀ : Y 0 →L[ℝ] Z 0 := ⟨L, hLc⟩
  have hsc : IsScOperator T₀ := gwIsoQOS_isScOperator_of_lvl T₀ fun m y => by
    obtain ⟨z, hz⟩ := hZ.ex m _ (hT m y)
    exact ⟨z, hZ.inj (hz.trans (hf _).symm)⟩
  refine ⟨hsc.toScOperator, fun y => ?_⟩
  rw [IsScOperator.toScOperator_zero]
  exact hf y

include hY in
lemma c1 (hr : 3 ≤ r) (y : Y 0) : G2bC1 (R y) := g2b_lift_contDiff_one (by omega) (hY.lvl 0 y)

include hY in
/-- **The derivatives at the points are continuous on `Y_0`**, `r ≥ 3`. -/
theorem D_cont (hr : 3 ≤ r) (v : ℝ × ℝ) (t : G1yaT) :
    Continuous fun y : Y 0 => g2b_D v (R y) t := by
  let Θ : Y 0 →ₗ[ℝ] C(G1yaT, E) :=
    { toFun := fun y => ⟨g2b_D v (R y), (hY.c1 hr y).D_cont v⟩
      map_add' := fun x y => ContinuousMap.ext fun t => by
        have := g2b_D_add (hY.c1 hr x) (hY.c1 hr y) v
        rw [← map_add] at this
        exact congrFun this t
      map_smul' := fun c x => ContinuousMap.ext fun t => by
        have := g2b_D_smul (hY.c1 hr x) c v
        rw [← map_smul] at this
        exact congrFun this t }
  have hΘ : Continuous Θ := Θ.continuous_of_seq_closed_graph fun u x g hu hg => by
    have h1 := ContinuousMap.tendsto_iff_tendstoUniformly.1 hg
    refine ContinuousMap.ext fun t => ?_
    have h2 : TendstoUniformly (fun n (s : ℝ) => Θ (u n) (t + g1ya_mk (s • v)))
        (fun s => g (t + g1ya_mk (s • v))) atTop := h1.comp _
    have h3 := hasDerivAt_of_tendstoUniformly (𝕜 := ℝ) h2
      (Eventually.of_forall fun n s => g2b_line (hY.c1 hr (u n)) v t s)
      (fun s => ((hY.cont (t + g1ya_mk (s • v))).tendsto x).comp hu) 0
    have h4 := g2b_line (hY.c1 hr x) v t 0
    have e : t + g1ya_mk ((0 : ℝ) • v) = t := by
      rw [zero_smul]; exact add_zero t
    rw [e] at h3 h4
    exact h3.unique h4
  exact (continuous_eval_const (F := C(G1yaT, E)) t).comp hΘ

include hY in
lemma dbar_cont (hr : 3 ≤ r) (τ : ℂ) (J : E →L[ℝ] E) (t : G1yaT) :
    Continuous fun y : Y 0 => g2b_dbar τ J (R y) t :=
  ((((hY.D_cont hr _ t).const_smul _).sub ((hY.D_cont hr _ t).const_smul _)).add
    (J.continuous.comp (hY.D_cont hr _ t))).const_smul _

end G2bRd

/-! ## The operator -/

section Op

variable {Y Z : ScBanach} {R : Y 0 →ₗ[ℝ] (G1yaT → E)} {S : Z 0 →ₗ[ℝ] (G1yaT → E)}
  (hY : G2bRd Y 3 R) (hZ : G2bRd Z 2 S) (J : E →L[ℝ] E)

lemma g2b_mem_shift {m : ℕ} {f : G1yaT → E} (h : f ∈ g1ya_Hk E (3 + m)) :
    f ∈ g1ya_Hk E (2 + m + 1) := by rwa [show 2 + m + 1 = 3 + m by omega]

include hY hZ in
/-- The inclusion `H^{3+m} ⊂ H^{2+m}`, as an sc-operator. -/
theorem g2b_exists_incl : ∃ O : ScOperator Y Z, ∀ y, S (O 0 y) = R y :=
  hY.exists_op hZ R (fun m y => g2b_Hk_mono (by omega) (hY.lvl m y)) hY.cont

include hY hZ in
/-- `∂_v`, followed by a fixed linear map `A` of `E`. -/
theorem g2b_exists_D (A : E →L[ℝ] E) (v : ℝ × ℝ) :
    ∃ O : ScOperator Y Z, ∀ y, S (O 0 y) = fun t => A (g2b_D v (R y) t) :=
  hY.exists_op hZ
    { toFun := fun y t => A (g2b_D v (R y) t)
      map_add' := fun x y => funext fun t => by
        rw [map_add, g2b_D_add (hY.c1 le_rfl x) (hY.c1 le_rfl y), Pi.add_apply, map_add]; rfl
      map_smul' := fun c x => funext fun t => by
        rw [map_smul, g2b_D_smul (hY.c1 le_rfl x), Pi.smul_apply, map_smul]; rfl }
    (fun m y => g2b_clm_mem A (g2b_D_mem (by omega) (g2b_mem_shift (hY.lvl m y)) v))
    fun t => A.continuous.comp (hY.D_cont le_rfl v t)

include hY hZ in
/-- **`D_τ`** as an sc-operator. -/
theorem g2b_exists_op (τ : ℂ) : ∃ O : ScOperator Y Z, ∀ y, S (O 0 y) = g2b_dbar τ J (R y) :=
  hY.exists_op hZ
    { toFun := fun y => g2b_dbar τ J (R y)
      map_add' := fun x y => by
        rw [map_add, g2b_dbar_add τ J (hY.c1 le_rfl x) (hY.c1 le_rfl y)]
      map_smul' := fun c x => by rw [map_smul, g2b_dbar_smul τ J (hY.c1 le_rfl x)]; rfl }
    (fun m y => g2b_dbar_mem τ J (by omega) (g2b_mem_shift (hY.lvl m y)))
    fun t => hY.dbar_cont le_rfl τ J t

/-- The inclusion. -/
def g2b_incl : ScOperator Y Z := (g2b_exists_incl hY hZ).choose

/-- `A ∘ ∂_v`. -/
def g2b_DO (A : E →L[ℝ] E) (v : ℝ × ℝ) : ScOperator Y Z := (g2b_exists_D hY hZ A v).choose

/-- **The sc-operator `D_τ : Y → Z`** with reading `½ (∂_s + J ∂_t)`. -/
def g2b_op (τ : ℂ) : ScOperator Y Z := (g2b_exists_op hY hZ J τ).choose

lemma g2b_incl_rd (m : ℕ) (y : Y m) :
    S (Z.toBase m (g2b_incl hY hZ m y)) = R (Y.toBase m y) := by
  rw [ScOperator.toBase_comm]; exact (g2b_exists_incl hY hZ).choose_spec _

lemma g2b_DO_rd (A : E →L[ℝ] E) (v : ℝ × ℝ) (m : ℕ) (y : Y m) :
    S (Z.toBase m (g2b_DO hY hZ A v m y)) = fun t => A (g2b_D v (R (Y.toBase m y)) t) := by
  rw [ScOperator.toBase_comm]; exact (g2b_exists_D hY hZ A v).choose_spec _

/-- **The reading of `D_τ w`** on every level. -/
theorem g2b_op_rd (τ : ℂ) (m : ℕ) (y : Y m) :
    S (Z.toBase m (g2b_op hY hZ J τ m y)) = g2b_dbar τ J (R (Y.toBase m y)) := by
  rw [ScOperator.toBase_comm]; exact (g2b_exists_op hY hZ J τ).choose_spec _

/-- The coefficients of the three operators. -/
def g2b_al (τ : ℂ) : ℝ := 1 / 2 * τ.re⁻¹

/-- The coefficients of the three operators. -/
def g2b_be (τ : ℂ) : ℝ := -(1 / 2 * (τ.im / τ.re))

/-- **`D_τ = α(τ) ∂_p + β(τ) ∂_q + ½ J ∂_q`** on every level. -/
theorem g2b_op_lvl (τ : ℂ) (m : ℕ) : g2b_op hY hZ J τ m =
    g2b_al τ • g2b_DO hY hZ (ContinuousLinearMap.id ℝ E) (1, 0) m +
      g2b_be τ • g2b_DO hY hZ (ContinuousLinearMap.id ℝ E) (0, 1) m +
      g2b_DO hY hZ ((1 / 2 : ℝ) • J) (0, 1) m := by
  refine ContinuousLinearMap.ext fun y => hZ.inj_lvl ?_
  simp only [add_apply, smul_apply, map_add, map_smul, g2b_op_rd, g2b_DO_rd]
  funext t
  simp only [Pi.add_apply, Pi.smul_apply, g2b_dbar, g2b_al, g2b_be,
    ContinuousLinearMap.id_apply]
  module

lemma g2b_al_contDiffAt {τ : ℂ} (hτ : 0 < τ.re) : ContDiffAt ℝ ∞ g2b_al τ :=
  contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.inv hτ.ne')

lemma g2b_be_contDiffAt {τ : ℂ} (hτ : 0 < τ.re) : ContDiffAt ℝ ∞ g2b_be τ :=
  (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.div
    Complex.reCLM.contDiff.contDiffAt hτ.ne')).neg

/-- **`τ ↦ D_τ` is norm continuous on every level**, on `Re τ > 0`. -/
theorem g2b_op_continuousAt {τ : ℂ} (hτ : 0 < τ.re) (m : ℕ) :
    ContinuousAt (fun τ => g2b_op hY hZ J τ m) τ := by
  simp only [g2b_op_lvl]
  exact (((g2b_al_contDiffAt hτ).continuousAt.smul continuousAt_const).add
    ((g2b_be_contDiffAt hτ).continuousAt.smul continuousAt_const)).add continuousAt_const

/-- **`(p, w) ↦ D_{τ₀+p} w` is of class `C^∞` on every level.** -/
theorem g2b_op_contDiffOn (τ₀ : ℂ) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun x : ℂ × Y m => g2b_op hY hZ J (τ₀ + x.1) m x.2)
      {x | 0 < (τ₀ + x.1).re} := by
  intro x hx
  have hx : 0 < (τ₀ + x.1).re := hx
  simp only [g2b_op_lvl]
  have h1 : ContDiffAt ℝ ∞ (fun x : ℂ × Y m => τ₀ + x.1) x := contDiffAt_const.add contDiffAt_fst
  have h2 : ∀ O : Y m →L[ℝ] Z m, ContDiffAt ℝ ∞ (fun x : ℂ × Y m => O x.2) x := fun O =>
    O.contDiff.contDiffAt.comp x contDiffAt_snd
  exact ((((g2b_al_contDiffAt hx).comp x h1).smul (h2 _)).add
    (((g2b_be_contDiffAt hx).comp x h1).smul (h2 _))).add (h2 _) |>.contDiffWithinAt

/-- **`(p, w) ↦ D_{τ₀+p} w` is sc-smooth** on every open set of `ℂ ⊕ Y` with `Re (τ₀ + p) > 0`. -/
theorem g2b_op_isScSmooth (τ₀ : ℂ) {U : Set ((parDom ℂ Y) 0)} (hU : IsOpen U)
    (h : ∀ x ∈ U, 0 < (τ₀ + x.1).re) :
    IsScSmooth (E := parDom ℂ Y) (F := Z) U fun x => g2b_op hY hZ J (τ₀ + x.1) 0 x.2 := by
  have e : ∀ m (x : (parDom ℂ Y) m), Z.toBase m (g2b_op hY hZ J (τ₀ + x.1) m x.2) =
      g2b_op hY hZ J (τ₀ + ((parDom ℂ Y).toBase m x).1) 0 ((parDom ℂ Y).toBase m x).2 := by
    intro m x
    rw [parDom_toBase, ScOperator.toBase_comm]
  refine IsScSmooth.of_contDiffOn_levels (relOpen_of_isOpen hU).isScDomain
    (fun m x _ => ⟨_, e m x⟩) fun m => ?_
  have e2 : levelMap (E := parDom ℂ Y) (F := Z)
      (fun x => g2b_op hY hZ J (τ₀ + x.1) 0 x.2) m =
      fun x : (parDom ℂ Y) m => g2b_op hY hZ J (τ₀ + x.1) m x.2 :=
    funext fun x => levelMap_eq_of_toBase_eq (e m x)
  rw [e2]
  refine (g2b_op_contDiffOn hY hZ J τ₀ m).mono fun x hx => ?_
  have := h _ hx
  rwa [parDom_toBase] at this

end Op

end GWMemoir
