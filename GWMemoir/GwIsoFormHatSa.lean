import GWMemoir.GwIsoMixLReg
import GWMemoir.GwIsoTorusInv

/-!
# The `(0,1)`-forms on the glued torus `S_a` at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (the fibre of `W`
over a stable map, p. 7: the `(0,1)`-forms along `u`, of class `H^{2+m}_loc` off the nodes) and
§3.1 (p. 66), for the glued surface `S_a` of the self-node of `sphereNode`
(`GWMemoir.GwIsoTorusSurf`), `0 < |a| < 1/2`, along the constant map `u ≡ 0` into `Q = E`.

`S_a` is the torus `ℂ / (iℤ + λℤ)` read through `Φ_a`; its charts are translations of `ℂ`
(`gwIsoTT_trans_eq`), so the tangent coordinate changes are the identity (`gwIsoFHS_tcc`) and
the complex structure is `i` in every chart.  The first vector `e₀` of a chart is `∂_s` of the
coordinate `ζ = s + it` of the torus.

* `gwIsoFHS_H M E k`: the maps `M → E` which are locally `H^k` at every point.
* `gwIsoFHS_forms J k`: the `(0,1)`-forms `ξ` on `S_a` along `u ≡ 0`, anti-linear for `J(0)`
  at every point (`S_a` has no nodes), whose readings `formAt` on `∂_s` and `∂_t` in the chart
  at every point are locally `H^k` there.
* **`gwIsoFHS_formEquiv`**: a form is determined by its value on `∂_s`; `ξ ↦ ξ(∂_s)` is a linear
  bijection from `gwIsoFHS_forms J k` onto the locally `H^k` maps `S_a → E`, with inverse
  `w ↦ (e₀ ↦ w, e₁ ↦ -J(0) w)` (anti-linearity gives `ξ(∂_t) = -J(0) ξ(∂_s)`).
* **`gwIsoFHS_formEquiv_pull`**: the derivative of `R_a` is `-1` (`gwIsoT_Rdiffeo_mfderiv`), so
  the pull-back along `R_a` (`gwIsoT_Rn`) reads `w ↦ -(w ∘ R_a)` on the values on `∂_s`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Locally `H^k` maps -/

section Hk

variable (M : Type*) [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The maps `M → E` which are locally `H^k` at every point**, a subspace. -/
def gwIsoFHS_H (k : ℕ) : Submodule ℝ (M → E) where
  carrier := {w | ∀ x, SobInvHloc k w x}
  zero_mem' _ := sobInvAt_const sobInv_LE2 (0 : E) _
  add_mem' h h' x := (h x).add (h' x)
  smul_mem' c _ h x := (h x).smul (h := fun _ => c) (Eventually.of_forall fun _ => contDiffAt_const)

variable {M E}

lemma gwIsoFHS_mem_H {k : ℕ} {w : M → E} : w ∈ gwIsoFHS_H M E k ↔ ∀ x, SobInvHloc k w x :=
  Iff.rfl

/-- **Locality** of `SobInvHloc`: it depends only on the germ at the point. -/
lemma gwIsoFHS_hloc_congr {k : ℕ} {f g : M → E} {x : M} (h : SobInvHloc k f x)
    (hfg : f =ᶠ[𝓝 x] g) : SobInvHloc k g x := by
  unfold SobInvHloc at h ⊢
  refine h.congr ?_
  have hc := continuousAt_extChartAt_symm (I := 𝓘(ℝ, E2)) x
  rw [ContinuousAt, extChartAt_to_inv] at hc
  filter_upwards [hc.eventually hfg] with v hv
  exact hv

/-- The class `SobInvAt` is kept by a continuous linear map of the values. -/
lemma gwIsoFHS_sobInvAt_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : (ℝ × ℝ) ≃L[ℝ] V} {k : ℕ} {g : V → E} {z : V} (h : SobInvAt L k g z) (T : E →L[ℝ] E) :
    SobInvAt L k (fun v => T (g v)) z :=
  ⟨T.continuous.continuousAt.comp h.1, h.2.mono fun _ hε ℓ => hε (ℓ.comp T)⟩

lemma gwIsoFHS_hloc_clm {k : ℕ} {w : M → E} {x : M} (h : SobInvHloc k w x) (T : E →L[ℝ] E) :
    SobInvHloc k (fun y => T (w y)) x :=
  gwIsoFHS_sobInvAt_clm h T

end Hk

/-! ## 2. The vectors `∂_s`, `∂_t` and the complex structure of `S_a` -/

section Vec

/-- `e₀ = ∂_s`. -/
abbrev gwIsoFHS_e0 : E2 := EuclideanSpace.single 0 1

/-- `e₁ = ∂_t`. -/
abbrev gwIsoFHS_e1 : E2 := EuclideanSpace.single 1 1

lemma gwIsoFHS_decomp (v : E2) : v = v 0 • gwIsoFHS_e0 + v 1 • gwIsoFHS_e1 := by
  ext i; fin_cases i <;> simp

lemma gwIsoFHS_E_symm (v : E2) : gwIsoT_E.symm v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
  rw [gwIsoT_E, Complex.orthonormalBasisOneI_repr_symm_apply]

lemma gwIsoFHS_E_apply (z : ℂ) : gwIsoT_E z = ![z.re, z.im] := by
  rw [gwIsoT_E, Complex.orthonormalBasisOneI_repr_apply]

lemma gwIsoFHS_Jc_e0 : gwIsoT_Jc gwIsoFHS_e0 = gwIsoFHS_e1 := by
  rw [gwIsoT_Jc_apply, gwIsoFHS_E_symm]
  ext i; fin_cases i <;> simp [gwIsoFHS_E_apply]

lemma gwIsoFHS_Jc_0 (v : E2) : gwIsoT_Jc v 0 = -v 1 := by
  rw [gwIsoT_Jc_apply, gwIsoFHS_E_symm, gwIsoFHS_E_apply]; simp

lemma gwIsoFHS_Jc_1 (v : E2) : gwIsoT_Jc v 1 = v 0 := by
  rw [gwIsoT_Jc_apply, gwIsoFHS_E_symm, gwIsoFHS_E_apply]; simp

lemma gwIsoFHS_mulL_neg_one (v : E2) : gwIsoT_mulL (-1) v = -v := by
  rw [gwIsoT_mulL_apply, neg_one_mul, map_neg, LinearIsometryEquiv.apply_symm_apply]

/-- A linear map on `E2` is determined by its values on `e₀`, `e₁`. -/
lemma gwIsoFHS_clm_apply {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (L : E2 →L[ℝ] F) (v : E2) : L v = v 0 • L gwIsoFHS_e0 + v 1 • L gwIsoFHS_e1 := by
  conv_lhs => rw [gwIsoFHS_decomp v]
  rw [map_add, map_smul, map_smul]

end Vec

/-! ## 3. The forms on `S_a` -/

section Forms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

local notation "Sa" => NodalSurface.S (gwIsoT_surf ha0 ha)
local notation "u0" => fun _ : NodalSurface.S (gwIsoT_surf ha0 ha) => (0 : E)

/-- **The tangent coordinate changes of `S_a` are the identity.** -/
lemma gwIsoFHS_tcc {x y : Sa} (hy : y ∈ (chartAt E2 x).source) :
    tangentCoordChange 𝓘(ℝ, E2) x y y = ContinuousLinearMap.id ℝ E2 :=
  (gwIsoTT_tcc (gwIsoT_e ha0 ha) x y y).trans
    (gwIsoT_tcc _ hy.2 (mem_chart_source E2 _))

/-- Near `x`, the reading of a form in the chart at `x` is the form itself. -/
lemma gwIsoFHS_formAt_eventually (x : Sa) (ξ : Form E (gwIsoT_surf ha0 ha)) (v : E2) :
    (fun y => formAt (u0) x ξ y v) =ᶠ[𝓝 x] fun y => ξ y v := by
  filter_upwards [(chartAt E2 x).open_source.mem_nhds (mem_chart_source E2 x)] with y hy
  rw [formAt_of_const (fun _ => rfl), gwIsoFHS_tcc ha0 ha hy]
  rfl

/-- The complex structure of `S_a` is `i` at every point. -/
lemma gwIsoFHS_j (x : Sa) : (gwIsoT_surf ha0 ha).j.J x = gwIsoT_Jc := rfl

/-- **Anti-linearity on `S_a`**: `L ∘ i = -J(0) ∘ L`, read on `e₀`: `L(∂_t) = -J(0) L(∂_s)`. -/
lemma gwIsoFHS_anti_e1 {x : Sa} {L : E2 →L[ℝ] E}
    (h : L ∈ (gwIsoT_surf ha0 ha).antiLinearForms J (0 : E) x) :
    L gwIsoFHS_e1 = -(J.J 0 (L gwIsoFHS_e0)) := by
  rw [NodalSurface.mem_antiLinearForms] at h
  have := h gwIsoFHS_e0
  rw [gwIsoFHS_j, gwIsoFHS_Jc_e0] at this
  rw [this, neg_neg]

variable (k : ℕ)

/-- **The `(0,1)`-forms on `S_a` of class `H^k_loc`**: anti-linear for `J(0)` at every point, and
read in the chart at every point `x`, their values on `∂_s` and `∂_t` are locally `H^k` at
`x`. -/
def gwIsoFHS_forms : Submodule ℝ (Form E (gwIsoT_surf ha0 ha)) where
  carrier := {ξ | IsAntiOff J (gwIsoT_surf ha0 ha) (u0) ξ ∧
    ∀ (x : Sa) (d : Fin 2),
      SobInvHloc k (fun y => formAt (u0) x ξ y (EuclideanSpace.single d 1)) x}
  zero_mem' := ⟨isAntiOff_zero J, fun x d => by
    simp only [formAt_zero, zero_apply]
    exact sobInvAt_const sobInv_LE2 (0 : E) _⟩
  add_mem' := by
    rintro ξ η ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨h1.add J h1', fun x d => ?_⟩
    simp only [formAt_add, add_apply]
    exact (h2 x d).add (h2' x d)
  smul_mem' := by
    rintro c ξ ⟨h1, h2⟩
    refine ⟨h1.smul J c, fun x d => ?_⟩
    simp only [formAt_smul, smul_apply]
    exact (h2 x d).smul (h := fun _ => c) (Eventually.of_forall fun _ => contDiffAt_const)

variable {J ha0 ha k}

lemma gwIsoFHS_anti_of_mem {ξ : Form E (gwIsoT_surf ha0 ha)} (h : ξ ∈ gwIsoFHS_forms J ha0 ha k)
    (x : Sa) : ξ x ∈ (gwIsoT_surf ha0 ha).antiLinearForms J (0 : E) x :=
  h.1 x (by intro p hp; exact absurd hp (Set.notMem_empty p))

/-- The value on `∂_s` of a form of `gwIsoFHS_forms` is locally `H^k`. -/
lemma gwIsoFHS_e0_mem {ξ : Form E (gwIsoT_surf ha0 ha)} (h : ξ ∈ gwIsoFHS_forms J ha0 ha k) :
    (fun y => ξ y gwIsoFHS_e0) ∈ gwIsoFHS_H Sa E k := fun x =>
  gwIsoFHS_hloc_congr (h.2 x 0) (gwIsoFHS_formAt_eventually ha0 ha x ξ _)

variable (J ha0 ha) in
/-- **The form with value `w` on `∂_s`**: `v ↦ v₀ w - v₁ J(0) w`. -/
def gwIsoFHS_ofVal (w : Sa → E) : Form E (gwIsoT_surf ha0 ha) := fun y =>
  (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (w y) +
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (-(J.J 0 (w y)))

lemma gwIsoFHS_ofVal_apply (w : Sa → E) (y : Sa) (v : E2) :
    gwIsoFHS_ofVal J ha0 ha w y v = v 0 • w y + v 1 • (-(J.J 0 (w y))) := by
  simp [gwIsoFHS_ofVal]

lemma gwIsoFHS_ofVal_e0 (w : Sa → E) (y : Sa) : gwIsoFHS_ofVal J ha0 ha w y gwIsoFHS_e0 = w y := by
  rw [gwIsoFHS_ofVal_apply]; simp

lemma gwIsoFHS_ofVal_e1 (w : Sa → E) (y : Sa) :
    gwIsoFHS_ofVal J ha0 ha w y gwIsoFHS_e1 = -(J.J 0 (w y)) := by
  rw [gwIsoFHS_ofVal_apply]; simp

lemma gwIsoFHS_ofVal_anti (w : Sa → E) (y : Sa) :
    gwIsoFHS_ofVal J ha0 ha w y ∈ (gwIsoT_surf ha0 ha).antiLinearForms J (0 : E) y := by
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  rw [gwIsoFHS_j, gwIsoFHS_ofVal_apply, gwIsoFHS_ofVal_apply, gwIsoFHS_Jc_0, gwIsoFHS_Jc_1]
  simp only [map_add, map_smul, map_neg, acs_sq J (0 : E), smul_neg, neg_neg, neg_smul]
  abel

lemma gwIsoFHS_ofVal_mem {w : Sa → E} (hw : w ∈ gwIsoFHS_H Sa E k) :
    gwIsoFHS_ofVal J ha0 ha w ∈ gwIsoFHS_forms J ha0 ha k := by
  refine ⟨fun x _ => gwIsoFHS_ofVal_anti w x, fun x d => ?_⟩
  refine gwIsoFHS_hloc_congr ?_ (gwIsoFHS_formAt_eventually ha0 ha x _ _).symm
  fin_cases d
  · change SobInvHloc k (fun y => gwIsoFHS_ofVal J ha0 ha w y gwIsoFHS_e0) x
    simp only [gwIsoFHS_ofVal_e0]
    exact hw x
  · change SobInvHloc k (fun y => gwIsoFHS_ofVal J ha0 ha w y gwIsoFHS_e1) x
    simp only [gwIsoFHS_ofVal_e1]
    exact gwIsoFHS_hloc_clm (hw x) (-(J.J 0))

variable (J ha0 ha k) in
/-- **The `(0,1)`-forms on `S_a` are their values on `∂_s`**: `ξ ↦ ξ(∂_s)` is a linear bijection
from the anti-linear forms of class `H^k_loc` onto the maps `S_a → E` which are locally `H^k`. -/
def gwIsoFHS_formEquiv : gwIsoFHS_forms J ha0 ha k ≃ₗ[ℝ] gwIsoFHS_H Sa E k where
  toFun ξ := ⟨fun y => ξ.1 y gwIsoFHS_e0, gwIsoFHS_e0_mem ξ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨gwIsoFHS_ofVal J ha0 ha w.1, gwIsoFHS_ofVal_mem w.2⟩
  left_inv ξ := by
    refine Subtype.ext (funext fun y => ContinuousLinearMap.ext fun v => ?_)
    change gwIsoFHS_ofVal J ha0 ha (fun y => ξ.1 y gwIsoFHS_e0) y v = ξ.1 y v
    rw [gwIsoFHS_ofVal_apply, gwIsoFHS_clm_apply (ξ.1 y) v,
      gwIsoFHS_anti_e1 J ha0 ha (gwIsoFHS_anti_of_mem ξ.2 y)]
  right_inv w := Subtype.ext (funext fun y => gwIsoFHS_ofVal_e0 w.1 y)

lemma gwIsoFHS_formEquiv_apply (ξ : gwIsoFHS_forms J ha0 ha k) (y : Sa) :
    (gwIsoFHS_formEquiv J ha0 ha k ξ : Sa → E) y = ξ.1 y gwIsoFHS_e0 := rfl

lemma gwIsoFHS_formEquiv_symm_apply (w : gwIsoFHS_H Sa E k) :
    ((gwIsoFHS_formEquiv J ha0 ha k).symm w : Form E (gwIsoT_surf ha0 ha)) =
      gwIsoFHS_ofVal J ha0 ha w.1 := rfl

/-! ## 4. The pull-back along `R_a` -/

/-- **The pull-back along `R_a` on the values on `∂_s`**: `(R_a^* ξ)(∂_s) = -ξ(∂_s) ∘ R_a`, since
the derivative of `R_a` is `-1`. -/
theorem gwIsoFHS_pull_e0 (ξ : Form E (gwIsoT_surf ha0 ha)) (x : Sa) :
    (gwIsoT_Rn ha0 ha).pullbackForm ξ x gwIsoFHS_e0 = -(ξ (gwIsoT_Rsa a x) gwIsoFHS_e0) := by
  have h : (gwIsoT_Rn ha0 ha).T x gwIsoFHS_e0 = -gwIsoFHS_e0 :=
    (congrArg (fun L : E2 →L[ℝ] E2 => L gwIsoFHS_e0) (gwIsoT_Rdiffeo_mfderiv ha0 ha x)).trans
      (gwIsoFHS_mulL_neg_one _)
  change ξ ((gwIsoT_Rn ha0 ha).φ x) ((gwIsoT_Rn ha0 ha).T x gwIsoFHS_e0) = _
  rw [h, map_neg, gwIsoT_Rn_apply]

/-- The pull-back along `R_a` keeps the anti-linear forms. -/
lemma gwIsoFHS_pull_anti {ξ : Form E (gwIsoT_surf ha0 ha)}
    (h : IsAntiOff J (gwIsoT_surf ha0 ha) (u0) ξ) :
    IsAntiOff J (gwIsoT_surf ha0 ha) (u0) ((gwIsoT_Rn ha0 ha).pullbackForm ξ) := fun x _ =>
  (gwIsoT_Rn ha0 ha).pullbackForm_mem J (h _ (by intro p hp; exact absurd hp (Set.notMem_empty p)))

/-- **The pull-back along `R_a` is `w ↦ -(w ∘ R_a)`** on the values on `∂_s`: if `R_a^* ξ` is
again of class `H^k_loc`, its value on `∂_s` is `-(ξ(∂_s) ∘ R_a)`. -/
theorem gwIsoFHS_formEquiv_pull (ξ : gwIsoFHS_forms J ha0 ha k)
    (h : (gwIsoT_Rn ha0 ha).pullbackForm ξ.1 ∈ gwIsoFHS_forms J ha0 ha k) (x : Sa) :
    (gwIsoFHS_formEquiv J ha0 ha k ⟨_, h⟩ : Sa → E) x =
      -((gwIsoFHS_formEquiv J ha0 ha k ξ : Sa → E) (gwIsoT_Rsa a x)) :=
  gwIsoFHS_pull_e0 ξ.1 x

/-- Conversely, a form whose value on `∂_s` is `-(w ∘ R_a)` for the value `w` of `ξ` is the
pull-back of `ξ` along `R_a`. -/
theorem gwIsoFHS_pull_eq_ofVal (ξ : gwIsoFHS_forms J ha0 ha k) :
    (gwIsoT_Rn ha0 ha).pullbackForm ξ.1 =
      gwIsoFHS_ofVal J ha0 ha (fun x => -(ξ.1 (gwIsoT_Rsa a x) gwIsoFHS_e0)) := by
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  have ha' := gwIsoFHS_pull_anti (J := J) ξ.2.1 x (by
    intro p hp; exact absurd hp (Set.notMem_empty p))
  rw [gwIsoFHS_ofVal_apply, gwIsoFHS_clm_apply _ v, gwIsoFHS_anti_e1 J ha0 ha ha',
    gwIsoFHS_pull_e0]

end Forms

end GWMemoir
