import GWMemoir.G2B6
import GWMemoir.G2B7
import GWMemoir.P1Hp1

/-!
# Complex linear operators for the family `(τ, w) ↦ D_τ w`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8) and
Theorem 4.6 (p. 101: the natural orientation); 2021 book, Definitions 6.4.1, 6.6.16, 12.5.4.

`Y`, `Z` are the spaces of maps `f : S¹ × S¹ → E` with levels `H^{3+m}`, `H^{2+m}`, read through
`R`, `S`, and `J² = -1` on `E`.  Over `{Re τ > 0} × Y` the section `(τ, w) ↦ D_τ w` has the
linearization `(a, h) ↦ D_τ h + (∂_a D_τ) w`, not onto: the range of `D_τ` is a complement of the
constants.

* `g2fPost`: the sc-operator `w ↦ J ∘ w`; `g2fC : w ↦ w(0)`, a constant map.
* `g2fL τ`: the operator `(a, h) ↦ D_τ h + h(0)`; **`g2fL_surj`**: it is onto;
  **`g2fL_J`**: complex linear for `i ⊕ J` and `J`; **`g2fL_eq`**: at smooth points it differs from
  the linearization by an sc⁺-operator.
* **`g2fMd`**: local data `P1olMd` for the section and the functions `T_z(τ, w) = (τ, w(z))`, at
  every smooth point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Module Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Y Z : ScBanach} {R : Y 0 →ₗ[ℝ] (G1yaT → E)} {S : Z 0 →ₗ[ℝ] (G1yaT → E)}

/-! ## 1. The operators `w ↦ J ∘ w` and `w ↦ w(0)` -/

section Post

variable {r : ℕ} (hY : G2bRd Y r R) (J : E →L[ℝ] E)

include hY in
theorem g2fPost_exists : ∃ O : ScOperator Y Y, ∀ y, R (O 0 y) = fun t => J (R y t) :=
  hY.exists_op hY
    { toFun := fun y t => J (R y t)
      map_add' := fun x y => funext fun t => by simp only [map_add, Pi.add_apply]
      map_smul' := fun c x => funext fun t => by
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
    (fun m y => g2b_clm_mem J (hY.lvl m y)) fun t => J.continuous.comp (hY.cont t)

/-- **`w ↦ J ∘ w`.** -/
def g2fPost : ScOperator Y Y := (g2fPost_exists hY J).choose

lemma g2fPost_rd (y : Y 0) (t : G1yaT) : R (g2fPost hY J 0 y) t = J (R y t) :=
  congrFun ((g2fPost_exists hY J).choose_spec y) t

lemma g2fPost_sq {J : E →L[ℝ] E} (hJ : ∀ x, J (J x) = -x) (y : Y 0) :
    g2fPost hY J 0 (g2fPost hY J 0 y) = -y :=
  hY.inj (funext fun t => by rw [g2fPost_rd, g2fPost_rd, hJ, map_neg, Pi.neg_apply])

end Post

section Ops

variable (hY : G2bRd Y 3 R) (hZ : G2bRd Z 2 S) (J : E →L[ℝ] E)

/-- The constant maps with values in the level `m`, bounded. -/
def g2fcst (m : ℕ) : E →L[ℝ] Z m := LinearMap.toContinuousLinearMap (hZ.cst m)

lemma g2fcst_apply (m : ℕ) (e : E) : g2fcst hZ m e = hZ.cst m e := rfl

/-- **`w ↦ w(0)`**, a constant map. -/
def g2fC : Y 0 →L[ℝ] Z 0 := (g2fcst hZ 0).comp (hY.ev 0 0)

lemma g2fC_rd (y : Y 0) (t : G1yaT) : S (g2fC hY hZ y) t = R y 0 := by
  have h := congrFun (hZ.cst_rd 0 (R y 0)) t
  rw [Z.toBase_zero] at h
  have h2 : hY.ev 0 0 y = R y 0 := by rw [G2bRd.ev_apply, Y.toBase_zero]
  change S (hZ.cst 0 (hY.ev 0 0 y)) t = _
  rw [h2]; exact h

/-- The operator `(a, h) ↦ D_τ h + h(0)`. -/
def g2fL (τ : ℂ) : (parDom ℂ Y) 0 →L[ℝ] Z 0 :=
  (g2b_op hY hZ J τ 0 + g2fC hY hZ).comp (ContinuousLinearMap.snd ℝ ℂ (Y 0))

lemma g2fL_apply (τ : ℂ) (v : (parDom ℂ Y) 0) :
    g2fL hY hZ J τ v = g2b_op hY hZ J τ 0 v.2 + g2fC hY hZ v.2 := rfl

variable {J} in
/-- **`(a, h) ↦ D_τ h + h(0)` is onto.** -/
theorem g2fL_surj {τ : ℂ} (hτ : 0 < τ.re) (hJ : ∀ x, J (J x) = -x) :
    Surjective (g2fL hY hZ J τ) := by
  intro z
  obtain ⟨y, v, hv⟩ := g2b_onto hτ hY hZ J hJ 0 z
  have hD : g2b_op hY hZ J τ 0 (hY.cst 0 (v - R y 0)) = 0 := by
    rw [g2b_op_eq_zero_iff hτ hY hZ J hJ]
    exact ⟨_, hY.cst_rd 0 _⟩
  refine ⟨((0 : ℂ), y + hY.cst 0 (v - R y 0)), ?_⟩
  rw [g2fL_apply]
  dsimp only
  rw [map_add, hD, add_zero, ← hv]
  refine congrArg _ (hZ.inj (funext fun t => ?_))
  have h1 := congrFun (hZ.cst_rd 0 v) t
  have h2 := congrFun (hY.cst_rd 0 (v - R y 0)) 0
  rw [Z.toBase_zero] at h1
  rw [Y.toBase_zero] at h2
  rw [g2fC_rd, map_add, Pi.add_apply]
  refine Eq.trans ?_ h1.symm
  exact (congrArg (R y 0 + ·) h2).trans (add_sub_cancel _ _)

variable {J} in
/-- **It is complex linear.** -/
theorem g2fL_J (τ : ℂ) (b : ℂ) (h : Y 0) :
    g2fL hY hZ J τ (b, g2fPost hY J 0 h) = g2fPost hZ J 0 (g2fL hY hZ J τ (b, h)) := by
  refine hZ.inj (funext fun t => ?_)
  have h1 := g2b_op_rd hY hZ J τ 0
  simp only [Z.toBase_zero, Y.toBase_zero] at h1
  rw [g2fPost_rd, g2fL_apply, g2fL_apply]
  dsimp only
  rw [map_add, map_add, Pi.add_apply, Pi.add_apply, g2fC_rd, g2fC_rd, h1, h1, map_add,
    g2fPost_rd]
  refine congrArg (· + _) ?_
  rw [show R (g2fPost hY J 0 h) = fun t => J (R h t) from funext (g2fPost_rd hY J h)]
  exact g2b_dbar_clm τ (J := J) J (fun _ => rfl) (hY.c1 le_rfl h) t

theorem g2fL_cont {τ : ℂ} (hτ : 0 < τ.re) : ContinuousAt (fun τ => g2fL hY hZ J τ) τ :=
  ((g2b_op_continuousAt hY hZ J hτ 0).add continuousAt_const).clm_comp continuousAt_const

/-! ## 2. The linearization -/

/-- The classical map `(p, v) ↦ D_{τ₀+p}(w₀ + v)`. -/
theorem g2fG_contDiffOn (x₀ : ℂ × Y 0) :
    ContDiffOn ℝ ∞ (fun u : ℂ × Y 0 => g2b_op hY hZ J (x₀.1 + u.1) 0 (x₀.2 + u.2))
      {u | 0 < (x₀.1 + u.1).re} := by
  have h := (g2b_op_contDiffOn hY hZ J x₀.1 0).comp
    (f := fun u : ℂ × Y 0 => (u.1, x₀.2 + u.2)) (s := {u | 0 < (x₀.1 + u.1).re})
    ((contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn) fun u hu => hu
  exact h

lemma g2fG_open (x₀ : ℂ × Y 0) : IsOpen {u : ℂ × Y 0 | 0 < (x₀.1 + u.1).re} :=
  isOpen_lt continuous_const (by fun_prop)

/-- **The linearization at `(p, v)` is `(a, h) ↦ D_τ h + α'(a) ∂_p w + β'(a) ∂_q w`**,
`τ = τ₀ + p`, `w = w₀ + v`. -/
theorem g2fG_deriv {x₀ : ℂ × Y 0} {u : ℂ × Y 0} (hu : 0 < (x₀.1 + u.1).re) (v : ℂ × Y 0) :
    fderiv ℝ (fun u : ℂ × Y 0 => g2b_op hY hZ J (x₀.1 + u.1) 0 (x₀.2 + u.2)) u v =
      g2b_op hY hZ J (x₀.1 + u.1) 0 v.2 +
        (fderiv ℝ g2b_al (x₀.1 + u.1) v.1 •
            g2b_DO hY hZ (ContinuousLinearMap.id ℝ E) (1, 0) 0 (x₀.2 + u.2) +
          fderiv ℝ g2b_be (x₀.1 + u.1) v.1 •
            g2b_DO hY hZ (ContinuousLinearMap.id ℝ E) (0, 1) 0 (x₀.2 + u.2)) := by
  have h1 : HasFDerivAt (fun u : ℂ × Y 0 => x₀.1 + u.1) (ContinuousLinearMap.fst ℝ ℂ (Y 0)) u :=
    hasFDerivAt_fst.const_add _
  have h2 : HasFDerivAt (fun u : ℂ × Y 0 => x₀.2 + u.2) (ContinuousLinearMap.snd ℝ ℂ (Y 0)) u :=
    hasFDerivAt_snd.const_add _
  have ha := ((g2b_al_contDiffAt hu).differentiableAt (by simp)).hasFDerivAt.comp u h1
  have hb := ((g2b_be_contDiffAt hu).differentiableAt (by simp)).hasFDerivAt.comp u h1
  have hO : ∀ O : Y 0 →L[ℝ] Z 0, HasFDerivAt (fun u : ℂ × Y 0 => O (x₀.2 + u.2)) _ u := fun O =>
    O.hasFDerivAt.comp u h2
  have key := ((ha.smul (hO (g2b_DO hY hZ (ContinuousLinearMap.id ℝ E) (1, 0) 0))).add
    (hb.smul (hO (g2b_DO hY hZ (ContinuousLinearMap.id ℝ E) (0, 1) 0)))).add
      (hO (g2b_DO hY hZ ((1 / 2 : ℝ) • J) (0, 1) 0))
  have e : (fun u : ℂ × Y 0 => g2b_op hY hZ J (x₀.1 + u.1) 0 (x₀.2 + u.2)) = fun u : ℂ × Y 0 =>
      g2b_al (x₀.1 + u.1) • g2b_DO hY hZ (ContinuousLinearMap.id ℝ E) (1, 0) 0 (x₀.2 + u.2) +
      g2b_be (x₀.1 + u.1) • g2b_DO hY hZ (ContinuousLinearMap.id ℝ E) (0, 1) 0 (x₀.2 + u.2) +
      g2b_DO hY hZ ((1 / 2 : ℝ) • J) (0, 1) 0 (x₀.2 + u.2) := by
    funext u
    rw [g2b_op_lvl]
    rfl
  rw [e]
  refine (congrArg (fun T : ℂ × Y 0 →L[ℝ] Z 0 => T v) key.fderiv).trans ?_
  rw [g2b_op_lvl]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    comp_apply]
  abel

/-- **At a smooth point the operator `(a, h) ↦ D_τ h + h(0)` differs from the linearization by an
sc⁺-operator.** -/
theorem g2fL_eq {x₀ : (parDom ℂ Y) 0} (hx₀ : x₀ ∈ (parDom ℂ Y).smooth) {u : (parDom ℂ Y) 0}
    (hus : u ∈ (parDom ℂ Y).smooth) (hu : 0 < (x₀.1 + u.1).re) :
    ∃ A : ScOperator (parDom ℂ Y) Z.shift, ∀ v : (parDom ℂ Y) 0,
      g2fL hY hZ J (x₀.1 + u.1) v =
        fderiv ℝ (fun u : ℂ × Y 0 => g2b_op hY hZ J (x₀.1 + u.1) 0 (x₀.2 + u.2)) u v +
          Z.toBase 1 (A 0 v) := by
  have hw : x₀.2 + u.2 ∈ Y.smooth :=
    Y.smooth.add_mem (par_snd_mem_smooth hx₀) (par_snd_mem_smooth hus)
  choose W hW using Y.mem_smooth_iff.1 hw
  let P := g2b_DO hY hZ (ContinuousLinearMap.id ℝ E) (1, 0)
  let Q := g2b_DO hY hZ (ContinuousLinearMap.id ℝ E) (0, 1)
  let α := fderiv ℝ g2b_al (x₀.1 + u.1)
  let β := fderiv ℝ g2b_be (x₀.1 + u.1)
  -- the operator on every level
  let N : ∀ m : ℕ, ℂ × Y 0 →L[ℝ] Z m := fun m =>
    ((g2fcst hZ m).comp (hY.ev 0 0)).comp (ContinuousLinearMap.snd ℝ ℂ (Y 0)) -
      ((α.smulRight (P m (W m))) + (β.smulRight (Q m (W m)))).comp
        (ContinuousLinearMap.fst ℝ ℂ (Y 0))
  have hN : ∀ m v, Z.toBase m (N m v) = g2fC hY hZ v.2 -
      (α v.1 • P 0 (x₀.2 + u.2) + β v.1 • Q 0 (x₀.2 + u.2)) := fun m v => by
    have h1 : Z.toBase m (g2fcst hZ m (hY.ev 0 0 v.2)) = g2fC hY hZ v.2 := by
      refine hZ.inj ?_
      refine (hZ.cst_rd m _).trans ?_
      funext t
      rw [g2fC_rd, G2bRd.ev_apply, Y.toBase_zero]
    have h2 : Z.toBase m (P m (W m)) = P 0 (x₀.2 + u.2) := by rw [ScOperator.toBase_comm, hW]
    have h3 : Z.toBase m (Q m (W m)) = Q 0 (x₀.2 + u.2) := by rw [ScOperator.toBase_comm, hW]
    change Z.toBase m (g2fcst hZ m (hY.ev 0 0 v.2) -
      (α v.1 • P m (W m) + β v.1 • Q m (W m))) = _
    rw [map_sub, map_add, map_smul, map_smul, h1, h2, h3]
  let A₀ : (parDom ℂ Y) 0 →L[ℝ] Z.shift 0 := N 1
  have hA : IsScOperator (E := parDom ℂ Y) (F := Z.shift) A₀ :=
    gwIsoQOS_isScOperator_of_lvl A₀ fun m x => by
      refine ⟨N (m + 1) ((parDom ℂ Y).toBase m x), Z.toBase_injective 1 ?_⟩
      refine (Z.shift_toBase m (N (m + 1) ((parDom ℂ Y).toBase m x))).symm.trans ?_
      exact (hN (m + 1) _).trans (hN 1 _).symm
  refine ⟨hA.toScOperator, fun v => ?_⟩
  rw [IsScOperator.toScOperator_zero, g2fG_deriv hY hZ J hu]
  refine (?_ : _ = _ + (g2fC hY hZ v.2 -
      (α v.1 • P 0 (x₀.2 + u.2) + β v.1 • Q 0 (x₀.2 + u.2)))).trans
    (congrArg _ (hN 1 v).symm)
  rw [g2fL_apply]
  abel

end Ops

/-! ## 3. Local data -/

section Md

variable (hY : G2bRd Y 3 R) (hZ : G2bRd Z 2 S) {J : E →L[ℝ] E} (hJ : ∀ x, J (J x) = -x)
  (u₀ : g2b_dom Y)

local notation "PB" => LocalBundle.basePolyfold (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
local notation "BB" => LocalBundle.bundle Z (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
local notation "SEC" => LocalBundle.sec (U := g2b_dom Y) (g2b_sec hY hZ J)

variable (J) in
/-- The complex structure `(i, J)` of `ℂ × E`. -/
def g2fjL : ℂ × E →L[ℝ] ℂ × E := g2b_I.prodMap J

variable (J) in
/-- The complex structure of the values of the functions `T_z`. -/
def g2fj (_ v : ℂ × E) : ℂ × E := g2fjL J v

lemma g2fjL_apply (v : ℂ × E) : g2fjL J v = (Complex.I * v.1, J v.2) := rfl

variable (R) in
/-- **The functions `T_z(τ, w) = (τ, w(z))`**, `z ∈ S¹ × S¹`. -/
def g2fT (z : G1yaT) (x : g2b_dom Y) : ℂ × E := (x.1.1, R x.1.2 z)

/-- The complex structure `ξ ↦ J ∘ ξ` of the fibres. -/
def g2fJF (J : E →L[ℝ] E) (x : g2b_dom Y) :
    (LocalBundle.proj (E := parDom ℂ Y) (U := g2b_dom Y) (F := Z) ⁻¹' {x}) →L[ℝ]
      (LocalBundle.proj (E := parDom ℂ Y) (U := g2b_dom Y) (F := Z) ⁻¹' {x}) where
  toLinearMap := ((LocalBundle.fibEquiv x).linearEquiv ℝ).symm.toLinearMap.comp
    ((g2fPost hZ J 0 : Z 0 →ₗ[ℝ] Z 0).comp ((LocalBundle.fibEquiv x).linearEquiv ℝ).toLinearMap)
  cont := (continuous_const.prodMk
    ((g2fPost hZ J 0).continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

lemma g2fJF_snd (x : g2b_dom Y)
    (v : LocalBundle.proj (E := parDom ℂ Y) (U := g2b_dom Y) (F := Z) ⁻¹' {x}) :
    (g2fJF hZ J x v).1 = (x, g2fPost hZ J 0 v.1.2) := rfl

/-- The derivative of `T_z`. -/
def g2fdT (z : G1yaT) : (parDom ℂ Y) 0 →L[ℝ] ℂ × E :=
  (ContinuousLinearMap.fst ℝ ℂ (Y 0)).prod
    ((hY.ev 0 z).comp (ContinuousLinearMap.snd ℝ ℂ (Y 0)))

lemma g2fdT_apply (z : G1yaT) (v : (parDom ℂ Y) 0) : g2fdT hY z v = (v.1, R v.2 z) := by
  refine Prod.ext rfl ?_
  change hY.ev 0 z v.2 = _
  rw [G2bRd.ev_apply, Y.toBase_zero]

/-- A map with values in `V` which is affine with a bounded linear part is sc-smooth. -/
theorem g2f_affine_smooth {F : ScBanach} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : F 0 →L[ℝ] V) (b : V) {U : Set (F 0)} (hU : IsScDomain F U) :
    IsScSmooth (F := ScBanach.const V) U fun u => b + A u := by
  have e : ∀ m (x : F m), (ScBanach.const V).toBase m (b + A (F.toBase m x) : V) =
      b + A (F.toBase m x) := fun m x => by rw [ScBanach.const_toBase]
  refine IsScSmooth.of_contDiffOn_levels hU (fun m x _ => ⟨_, e m x⟩) fun m => ?_
  have e2 : levelMap (F := ScBanach.const V) (fun u => b + A u) m =
      fun x : F m => (b + A (F.toBase m x) : V) :=
    funext fun x => levelMap_eq_of_toBase_eq (e m x)
  rw [e2]
  exact (contDiff_const.add (A.contDiff.comp (F.toBase m).contDiff)).contDiffOn

/-- The chart point `v` of the chart centred at `x` is the point `x + v`. -/
theorem g2f_chart_symm {x : g2b_dom Y} (he : (x : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth)
    {v : (parDom ℂ Y) 0} (hv : v ∈ (g2b_chart u₀ Z he).U) :
    (((g2b_chart u₀ Z he).φ.symm v : g2b_dom Y) : (parDom ℂ Y) 0) = v + x := by
  have hve := LocalBundle.add_mem_of_mem_centred_U (F := Z)
    (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
    (TrivialBundle.univ_eq_univPres (parDom ℂ Y)) he hv.1
  exact (LocalBundle.baseChart (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y)))
    u₀).toPartialEquiv.right_inv hve

/-- The chart. -/
theorem g2f_chart_apply {x : g2b_dom Y} (he : (x : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth)
    (y : g2b_dom Y) : (g2b_chart u₀ Z he).φ y = (y : (parDom ℂ Y) 0) - (x : (parDom ℂ Y) 0) := rfl

theorem g2f_chart_full {x : g2b_dom Y} (he : (x : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth) :
    P1olFull (g2b_chart u₀ Z he) := fun z _ k =>
  LocalBundle.centred_R_apply (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
    (TrivialBundle.univ_eq_univPres (parDom ℂ Y)) he (z, k)

section At

variable {x₀ : g2b_dom Y} (he : (x₀ : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth)

lemma g2f_ball_lt {u : (parDom ℂ Y) 0}
    (hu : u ∈ ball ((g2b_chart u₀ Z he).φ x₀ : (parDom ℂ Y) 0) x₀.1.1.re) : ‖u.1‖ < x₀.1.1.re := by
  have h := mem_ball_iff_norm.1 hu
  have e : ((g2b_chart u₀ Z he).φ x₀ : (parDom ℂ Y) 0) = 0 := g2b_chart_self u₀ he
  rw [e] at h
  have h1 : ‖u‖ < x₀.1.1.re := (congrArg norm (sub_zero u)).symm.trans_lt h
  exact (norm_fst_le u).trans_lt h1

lemma g2f_ball_re {u : (parDom ℂ Y) 0}
    (hu : u ∈ ball ((g2b_chart u₀ Z he).φ x₀ : (parDom ℂ Y) 0) x₀.1.1.re) :
    0 < (x₀.1.1 + u.1).re := g2b_re_pos (g2f_ball_lt u₀ he hu)

/-- The complex linear operators near a smooth point. -/
def g2fLocal : P1olLocal (g2b_chart u₀ Z he) SEC ((g2b_chart u₀ Z he).φ x₀) x₀.1.1.re where
  full := g2f_chart_full u₀ he
  ball_sub := fun u hu => by
    rw [g2b_chart_U]
    exact g2f_ball_lt u₀ he hu
  G := g2b_loc hY hZ J x₀
  principal := fun u hu => g2b_chart_principal hY hZ J u₀ he (by
    rw [g2b_chart_U]
    exact g2f_ball_lt u₀ he hu)
  G' := fun u => fderiv ℝ (g2b_loc hY hZ J x₀) u
  deriv := fun u hu => ((((g2fG_contDiffOn hY hZ J x₀.1).contDiffAt
    ((g2fG_open x₀.1).mem_nhds (g2f_ball_re u₀ he hu))).differentiableAt (by simp)).hasFDerivAt)
  deriv_cont := ((g2fG_contDiffOn hY hZ J x₀.1).continuousOn_fderiv_of_isOpen
    (g2fG_open x₀.1) (by simp)).mono fun u hu => g2f_ball_re u₀ he hu
  L := fun u => g2fL hY hZ J (x₀.1.1 + (show (parDom ℂ Y) 0 from u).1)
  L_surj := fun u hu _ => g2fL_surj hY hZ (g2f_ball_re u₀ he hu) hJ
  L_eq := fun u hu hus => g2fL_eq hY hZ J he hus (g2f_ball_re u₀ he hu)
  J := fun _ => (g2b_I.prodMap (g2fPost hY J 0) : ℂ × Y 0 →L[ℝ] ℂ × Y 0)
  J_sq := fun u _ _ v => Prod.ext (by
    change Complex.I * (Complex.I * v.1) = -v.1
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]) (g2fPost_sq hY hJ v.2)
  I := fun _ => g2fPost hZ J 0
  I_sq := fun u _ _ v => g2fPost_sq hZ hJ v
  lin := fun u _ _ v => g2fL_J hY hZ _ _ v.2
  L_seg := fun u₁ h₁ _ u₂ h₂ _ => by
    refine continuous_iff_continuousAt.2 fun s => ?_
    have hs := P1olLocal.sg_mem (c := g2b_chart u₀ Z he) h₁ h₂ s
    refine ContinuousAt.comp (f := fun s : ℝ => x₀.1.1 +
      (show (parDom ℂ Y) 0 from P1olLocal.sg (c := g2b_chart u₀ Z he) u₁ u₂ s).1)
      (g := fun τ => g2fL hY hZ J τ) (g2fL_cont hY hZ J (g2f_ball_re u₀ he hs)) ?_
    exact (continuous_const.add (continuous_fst.comp
      (P1olLocal.sg_cont (c := g2b_chart u₀ Z he)))).continuousAt
  J_seg := fun _ _ _ _ _ _ => continuous_const

/-- **The derivatives of the functions `T_z`** at the smooth points, in the chart. -/
theorem g2fT_ev (z : G1yaT) (y : g2b_dom Y) (hy : y ∈ (g2b_chart u₀ Z he).φ.source)
    (hs : y ∈ (PB).smoothSet) :
    P1olEv (B := BB) (chartPtOf (g2b_chart u₀ Z he) (g2b_chart_isChart u₀ he) hy hs) (g2fT R z)
      fun v => g2fdT hY z v.1 := by
  let c := g2b_chart u₀ Z he
  let p := chartPtOf (B := BB) c (g2b_chart_isChart u₀ he) hy hs
  have hz : p.z ∈ c.φ.model.E.lvlSet c.U 1 := p.mem_U
  let g₀ : c.φ.model.E 0 → ℂ × E := fun u => g2fdT hY z x₀.1 + g2fdT hY z u
  have h1 : EqOn g₀ (fun u => g2fT R z (c.φ.symm (StrongRetr.r c.R u))) c.U := fun u hu => by
    have h2 := g2f_chart_symm (Z := Z) u₀ he hu
    have h3 : StrongRetr.r c.R u = u := p1ol_full_r (g2f_chart_full u₀ he) hu
    have h4 : g2fdT hY z x₀.1 + g2fdT hY z u = g2fT R z (c.φ.symm u) := by
      refine (map_add (g2fdT hY z) _ _).symm.trans ((g2fdT_apply hY z _).trans ?_)
      exact congrArg (fun w : (parDom ℂ Y) 0 => (w.1, R w.2 z)) ((add_comm _ _).trans h2.symm)
    exact h4.trans (congrArg (fun u => g2fT R z (c.φ.symm u)) h3.symm)
  have hsc : IsScSmooth (E := c.φ.model.E) (F := ScBanach.const (ℂ × E)) c.U g₀ :=
    g2f_affine_smooth (F := parDom ℂ Y) (g2fdT hY z) (g2fdT hY z x₀.1) c.relOpen.isScDomain
  have hD : HasFDerivAt (fun u : (parDom ℂ Y) 0 => g2fdT hY z x₀.1 + g2fdT hY z u) (g2fdT hY z)
      ((parDom ℂ Y).toBase 1 p.z) := (g2fdT hY z).hasFDerivAt.const_add _
  have h3 := scDeriv_eq_of_hasFDerivAt (E := parDom ℂ Y) (F := ScBanach.const (ℂ × E)) c.relOpen
    hsc.isSc1 hz hD
  have h4 := (scDeriv_congr c.relOpen.isScDomain hsc.isSc1 h1 hz).trans h3
  exact ⟨c.U, c.relOpen, subset_rfl, hz, (hsc.congr c.relOpen.isScDomain h1).isSc1, fun v =>
    (congrArg (fun A : (parDom ℂ Y) 0 →L[ℝ] ℂ × E => A v.1) h4).symm⟩

/-- **Local data at every smooth point**: the operators `(a, h) ↦ D_τ h + h(0)`, complex linear and
onto, with the structure of the functions `T_z` and the structure `ξ ↦ J ∘ ξ` of the fibres. -/
def g2fMd : P1olMd BB SEC (g2fj J) (g2fT R) (fun x v => g2fJF hZ J x v) x₀ where
  c := g2b_chart u₀ Z he
  hc := g2b_chart_isChart u₀ he
  mem := g2b_chart_mem u₀ he
  ρ := x₀.1.1.re
  ρ_pos := x₀.2
  D := g2fLocal hY hZ hJ u₀ he
  de := fun z _ v => g2fdT hY z v
  ev := fun z y hy hs _ => g2fT_ev hY u₀ he z y hy hs
  inj := fun y _ _ _ v v' h => by
    have h1 := fun z => (g2fdT_apply hY z v).symm.trans ((h z).trans (g2fdT_apply hY z v'))
    have h2 : v.1 = v'.1 := (Prod.mk.inj (h1 0)).1
    have h3 : v.2 = v'.2 := hY.inj (funext fun z => (Prod.mk.inj (h1 z)).2)
    exact Prod.ext h2 h3
  dJ := fun z y _ _ _ v => by
    refine (g2fdT_apply hY z _).trans ?_
    refine Eq.trans ?_ (congrArg (g2fjL J) (g2fdT_apply hY z v).symm)
    exact Prod.ext rfl (g2fPost_rd hY J v.2 z)
  hK := fun y _ _ _ v => rfl

end At

/-! ## 4. The natural orientation -/

include hJ in
/-- **The natural orientation of `(τ, w) ↦ D_τ w`** (Definition 12.5.4): there is exactly one
orientation which at every smooth point is the complex one for the structure `(i, J)` of
`T(ℂ × Y)`, read through the functions `(τ, w(z))`, and the structure `ξ ↦ J ∘ ξ` of the fibres. -/
theorem g2f_exists (hX : (PB).IsTame) (hb : (PB).AdmitsBumpFunctions)
    (hft : (BB).IsScFredholmSectionTame SEC) :
    ∃! o : ∀ x (hs : x ∈ (PB).smoothSet), Orx SEC hft.toIsScFredholmSection x hs,
      P1onIsSectionOr hft o ∧ ∀ x hs,
        P1zbCx (B := BB) hft.toIsScFredholmSection (g2fj J) (g2fT R) (g2fJF hZ J) x hs
          (o x hs) := by
  obtain ⟨o, ho, hoo⟩ := p1hp_exists (B := BB) (j := g2fj J) (T := g2fT R) (J := g2fJF hZ J)
    hX hb hft (p1ohThin_univ PB)
    fun x _ hs => ⟨g2fMd hY hZ hJ u₀ (g2b_smooth_of u₀ x hs)⟩
  exact ⟨o, ⟨ho, fun x hs => hoo x (mem_univ x) hs⟩, fun o' ho' =>
    p1hp_unique hX hb hft (p1ohThin_univ PB) ho'.1 ho
      (fun x _ hs => ho'.2 x hs) hoo⟩

end Md

end GWMemoir
