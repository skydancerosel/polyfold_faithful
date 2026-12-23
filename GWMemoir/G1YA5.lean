import GWMemoir.G1YA4

/-!
# The action of `SL₂(ℤ)` on the torus chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 61–70), at the
self-node of `sphereNode`, for the constant map into `Q = E`.

The point `(τ, w)` of the torus chart `𝒯 = {Re τ > 0} × K_{a_*}` stands for the map
`⊕_{a_*} η_w` on `S¹ × S¹ = ℂ / (iℤ + τℤ)`, `ζ = x τ + i y`.  For `M = (p, q; r, s) ∈ SL₂(ℤ)` the
map `(x, y) ↦ M (x, y)` is, on `ℂ`, the multiplication by `1/(p + i q τ)`, from the lattice of
`τ` to the lattice of `M · τ = (s τ - i r)/(p + i q τ)`.

* `g1ya_mob`, `g1ya_mob_re`, `g1ya_mob_mul`, `g1ya_mob_one`, `g1ya_mob_neg_one`: the action on the
  half plane `Re τ > 0`.
* **`g1ya_mob_pi`**: `π_{M·τ}(ζ/(p + i q τ)) = M (π_τ ζ)`.
* `g1ya_torAct`, **`g1ya_torAct_smooth`**: `M · (τ, w) = (M · τ, P_{M⁻¹} w)` is an sc-smooth map of
  the M-polyfold `𝒯`; **`g1ya_torMulAction`**: an action of the group `SL₂(ℤ)`;
  `g1ya_torAct_neg_one`: `-1` acts by `(τ, w) ↦ (τ, R w)`.
* **`g1ya_torAct_lift`**: the maps of `(τ, w)` and `M · (τ, w)` correspond under
  `ζ ↦ ζ/(p + i q τ)`: `M` gives an isomorphism of the two stable maps.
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

/-! ## 1. The action on the shapes -/

section Mob

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The denominator `p + i q τ`. -/
def g1ya_den (M : SL2) (τ : ℂ) : ℂ := (M.1 0 0 : ℂ) + Complex.I * (M.1 0 1 : ℂ) * τ

/-- **`M · τ = (s τ - i r)/(p + i q τ)`.** -/
def g1ya_mob (M : SL2) (τ : ℂ) : ℂ :=
  ((M.1 1 1 : ℂ) * τ - (M.1 1 0 : ℂ) * Complex.I) / g1ya_den M τ

lemma g1ya_det (M : SL2) :
    (M.1 0 0 : ℝ) * (M.1 1 1 : ℝ) - (M.1 0 1 : ℝ) * (M.1 1 0 : ℝ) = 1 := by
  have h := M.2
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

lemma g1ya_detC (M : SL2) :
    (M.1 0 0 : ℂ) * (M.1 1 1 : ℂ) - (M.1 0 1 : ℂ) * (M.1 1 0 : ℂ) = 1 := by
  have h := M.2
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

variable {τ : ℂ} (hτ : 0 < τ.re)

lemma g1ya_den_re (M : SL2) (τ : ℂ) : (g1ya_den M τ).re = M.1 0 0 - M.1 0 1 * τ.im := by
  simp [g1ya_den]
  try ring

lemma g1ya_den_im (M : SL2) (τ : ℂ) : (g1ya_den M τ).im = M.1 0 1 * τ.re := by
  simp [g1ya_den]

include hτ in
lemma g1ya_den_ne (M : SL2) : g1ya_den M τ ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [g1ya_den_re, Complex.zero_re] at h1
  rw [g1ya_den_im, Complex.zero_im] at h2
  have h3 : (M.1 0 1 : ℝ) = 0 := (mul_eq_zero.1 h2).resolve_right hτ.ne'
  rw [h3, zero_mul, sub_zero] at h1
  have := g1ya_det M
  rw [h1, h3] at this
  norm_num at this

/-- `Re (M · τ) = Re τ / |p + i q τ|²`. -/
lemma g1ya_mob_re (M : SL2) (τ : ℂ) :
    (g1ya_mob M τ).re = τ.re / Complex.normSq (g1ya_den M τ) := by
  rw [g1ya_mob, Complex.div_re, ← add_div, g1ya_den_re, g1ya_den_im]
  congr 1
  have h := g1ya_det M
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.I_re, Complex.I_im]
  linear_combination τ.re * h

include hτ in
lemma g1ya_mob_pos (M : SL2) : 0 < (g1ya_mob M τ).re := by
  rw [g1ya_mob_re]
  exact div_pos hτ (Complex.normSq_pos.2 (g1ya_den_ne hτ M))

include hτ in
/-- `1/(p + i q τ)` carries the basis of the lattice of `τ` to the basis of the lattice of
`M · τ`, by the matrix `M`. -/
lemma g1ya_mob_basis (M : SL2) (x y : ℂ) :
    (x * τ + y * Complex.I) / g1ya_den M τ =
      ((M.1 0 0 : ℂ) * x + (M.1 0 1 : ℂ) * y) * g1ya_mob M τ +
        ((M.1 1 0 : ℂ) * x + (M.1 1 1 : ℂ) * y) * Complex.I := by
  have h := g1ya_den_ne hτ M
  have hd := g1ya_detC M
  rw [g1ya_mob, div_eq_iff h, add_mul, mul_assoc _ (_ / _) _, div_mul_cancel₀ _ h, g1ya_den]
  linear_combination (-(x * τ + y * Complex.I)) * hd -
    ((M.1 1 0 : ℂ) * x + (M.1 1 1 : ℂ) * y) * (M.1 0 1 : ℂ) * τ * Complex.I_sq

lemma g1ya_mob_one (τ : ℂ) : g1ya_mob 1 τ = τ := by
  simp [g1ya_mob, g1ya_den]

lemma g1ya_mob_neg_one (τ : ℂ) : g1ya_mob (-1) τ = τ := by
  simp [g1ya_mob, g1ya_den]

include hτ in
lemma g1ya_den_mul (M N : SL2) :
    g1ya_den (M * N) τ = g1ya_den M (g1ya_mob N τ) * g1ya_den N τ := by
  have h := g1ya_den_ne hτ N
  have e : g1ya_mob N τ * g1ya_den N τ = (N.1 1 1 : ℂ) * τ - (N.1 1 0 : ℂ) * Complex.I :=
    div_mul_cancel₀ _ h
  have e2 : g1ya_den M (g1ya_mob N τ) * g1ya_den N τ = (M.1 0 0 : ℂ) * g1ya_den N τ +
      Complex.I * (M.1 0 1 : ℂ) * (g1ya_mob N τ * g1ya_den N τ) := by
    rw [g1ya_den]; ring
  rw [e2, e]
  simp only [g1ya_den, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  linear_combination ((M.1 0 1 : ℂ) * (N.1 1 0 : ℂ)) * Complex.I_sq

include hτ in
/-- **The action on the half plane is multiplicative.** -/
theorem g1ya_mob_mul (M N : SL2) : g1ya_mob (M * N) τ = g1ya_mob M (g1ya_mob N τ) := by
  have h := g1ya_den_ne hτ N
  have h' := g1ya_den_ne (g1ya_mob_pos hτ N) M
  have e : g1ya_mob N τ * g1ya_den N τ = (N.1 1 1 : ℂ) * τ - (N.1 1 0 : ℂ) * Complex.I :=
    div_mul_cancel₀ _ h
  change _ / g1ya_den (M * N) τ = ((M.1 1 1 : ℂ) * g1ya_mob N τ - (M.1 1 0 : ℂ) * Complex.I) /
    g1ya_den M (g1ya_mob N τ)
  rw [g1ya_den_mul hτ, div_eq_div_iff (mul_ne_zero h' h) h']
  have e2 : ((M.1 1 1 : ℂ) * g1ya_mob N τ - (M.1 1 0 : ℂ) * Complex.I) * g1ya_den N τ =
      (((M * N).1 1 1 : ℤ) : ℂ) * τ - (((M * N).1 1 0 : ℤ) : ℂ) * Complex.I := by
    rw [sub_mul, mul_assoc, e]
    simp only [g1ya_den, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    linear_combination (-((M.1 1 0 : ℂ) * (N.1 0 1 : ℂ) * τ)) * Complex.I_sq
  rw [← e2]
  ring

include hτ in
lemma g1ya_pi_basis (x y : ℝ) : g1ya_pi τ ((x : ℂ) * τ + (y : ℂ) * Complex.I) = g1ya_mk (x, y) := by
  have h1 : ((x : ℂ) * τ + (y : ℂ) * Complex.I).re = x * τ.re := by simp
  have h2 : ((x : ℂ) * τ + (y : ℂ) * Complex.I).im = x * τ.im + y := by simp
  rw [g1ya_pi, h1, h2, mul_div_assoc, div_self hτ.ne', mul_one]
  exact congrArg g1ya_mk (Prod.ext rfl (by ring))

include hτ in
/-- `ζ = x τ + i y`. -/
lemma g1ya_basis (ζ : ℂ) : ((ζ.re / τ.re : ℝ) : ℂ) * τ +
    ((ζ.im - τ.im * (ζ.re / τ.re) : ℝ) : ℂ) * Complex.I = ζ := by
  have := hτ.ne'
  apply Complex.ext
  · simp [this]
  · simp
    ring

include hτ in
/-- **`M` on `S¹ × S¹` is the multiplication by `1/(p + i q τ)` on `ℂ`**, from the lattice of `τ`
to the lattice of `M · τ`. -/
theorem g1ya_mob_pi (M : SL2) (ζ : ℂ) :
    g1ya_pi (g1ya_mob M τ) (ζ / g1ya_den M τ) = g1ya_sl M (g1ya_pi τ ζ) := by
  set x : ℝ := ζ.re / τ.re
  set y : ℝ := ζ.im - τ.im * (ζ.re / τ.re)
  have h1 : (x : ℂ) * τ + (y : ℂ) * Complex.I = ζ := g1ya_basis hτ ζ
  have h2 : g1ya_pi τ ζ = g1ya_mk (x, y) := rfl
  rw [h2, g1ya_sl_mk, ← h1, g1ya_mob_basis hτ]
  have h3 := g1ya_pi_basis (g1ya_mob_pos hτ M) ((M.1 0 0 : ℝ) * x + (M.1 0 1 : ℝ) * y)
    ((M.1 1 0 : ℝ) * x + (M.1 1 1 : ℝ) * y)
  push_cast at h3
  exact h3

lemma g1ya_mob_contDiffOn (M : SL2) :
    ContDiffOn ℝ ∞ (g1ya_mob M) (g1ya_half : Set ℂ) := by
  have h1 : ContDiff ℝ ∞ (g1ya_den M) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ ∞ fun τ : ℂ => (M.1 1 1 : ℂ) * τ - (M.1 1 0 : ℂ) * Complex.I :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have h3 : ContDiffOn ℝ ∞ (fun τ => (g1ya_den M τ)⁻¹) (g1ya_half : Set ℂ) :=
    h1.contDiffOn.inv fun τ hτ => g1ya_den_ne hτ M
  exact (h2.contDiffOn.mul h3).congr fun τ _ => div_eq_mul_inv _ _

end Mob

/-! ## 2. The action on the torus chart -/

section Act

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ
local notation "SE" => sectionSc A δ h0 hmono hD
local notation "OT" => g1ya_torO S j hD hF hδ0 hβ hc1
local notation "LL" => g1ya_slOp S j hD hS hF hδ0 hβ hc0 hc1

/-- **`M · (τ, w) = (M · τ, P_{M⁻¹} w)`** on the torus chart. -/
def g1ya_torAct (M : SL2) (q : OT) : OT :=
  ULift.up ⟨(g1ya_mob M q.down.1.1, LL M 0 q.down.1.2),
    (g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).2
      ⟨g1ya_mob_pos ((g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).1 q.down.2).1 M,
        g1ya_slOp_proj S j hD hS hF hδ0 hβ hc0 hc1 M _⟩⟩

local notation "TA" => g1ya_torAct S j hD hS hF hδ0 hβ hc0 hc1

/-- **Every `M ∈ SL₂(ℤ)` acts by an sc-smooth map of the torus chart.** -/
theorem g1ya_torAct_smooth (M : SL2) :
    (g1ya_torPoly S j hD hF hδ0 hβ hc1).IsScSmoothMap (g1ya_torPoly S j hD hF hδ0 hβ hc1)
      (TA M) := by
  have hU := isScDomain_famDom (X := SE) g1ya_isOpen_half
  have h1 : IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := ScBanach.const ℂ)
      (famDom SE g1ya_half) (fun p => g1ya_mob M p.1) :=
    IsScSmooth.of_contDiffOn_finiteDimensional hU
      ((g1ya_mob_contDiffOn M).comp contDiff_fst.contDiffOn fun p hp => hp)
  have h2 := IsScSmooth.comp hU (isScDomain_univ SE) ((LL M).isScSmooth (isScDomain_univ SE))
    (((ScBanach.const ℂ).prodSndOp SE).isScSmooth hU) fun _ _ => mem_univ _
  exact saC_isScSmoothOn_retract _ _ _ _ isOpen_univ hU (h1.scPair hU h2)
    (fun x _ => ((g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).1 x.down.2).1) fun _ _ => rfl

theorem g1ya_torAct_mul (M N : SL2) (q : OT) : TA (M * N) q = TA M (TA N q) := by
  refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ ?_))
  · exact g1ya_mob_mul ((g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).1 q.down.2).1 M N
  · change LL (M * N) 0 q.down.1.2 = LL M 0 (LL N 0 q.down.1.2)
    rw [g1ya_slOp_mul]
    rfl

theorem g1ya_torAct_one (q : OT) : TA 1 q = q :=
  ULift.ext _ _ (Subtype.ext (Prod.ext (g1ya_mob_one _)
    (g1ya_slOp_one_of_mem S j hD hS hF hδ0 hβ hc0 hc1
      ((g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).1 q.down.2).2)))

/-- **The action of `SL₂(ℤ)` on the torus chart.** -/
@[reducible] def g1ya_torMulAction : MulAction SL2 OT where
  smul := TA
  one_smul := g1ya_torAct_one S j hD hS hF hδ0 hβ hc0 hc1
  mul_smul := g1ya_torAct_mul S j hD hS hF hδ0 hβ hc0 hc1

/-- **`-1` acts by `(τ, w) ↦ (τ, R w)`**, `R` the reflection of `H^{3,δ₀}_c`. -/
theorem g1ya_torAct_neg_one (q : OT) :
    (TA (-1) q).down.1 =
      (q.down.1.1, gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 q.down.1.2) :=
  Prod.ext (g1ya_mob_neg_one _) (g1ya_slOp_neg_one S j hD hS hF hδ0 hβ hc0 hc1
    ((g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).1 q.down.2).2)

/-- **`M` gives an isomorphism of the stable maps of `(τ, w)` and `M · (τ, w)`**: the maps
correspond under `ζ ↦ ζ/(p + i q τ)` on `ℂ`. -/
theorem g1ya_torAct_lift (M : SL2) (q : OT) (ζ : ℂ) :
    g1ya_G hD β hc0 (gwIsoKP_a1_half hF hc1) (TA M q).down.1.2
        (g1ya_pi (TA M q).down.1.1 (ζ / g1ya_den M q.down.1.1)) =
      g1ya_G hD β hc0 (gwIsoKP_a1_half hF hc1) q.down.1.2 (g1ya_pi q.down.1.1 ζ) := by
  have hτ := ((g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).1 q.down.2).1
  have h1 : g1ya_pi (TA M q).down.1.1 (ζ / g1ya_den M q.down.1.1) =
      g1ya_sl M (g1ya_pi q.down.1.1 ζ) := g1ya_mob_pi hτ M ζ
  rw [h1]
  refine (congrFun (g1ya_slOp_G S j hD hS hF hδ0 hβ hc0 hc1 M q.down.1.2) _).trans ?_
  refine congrArg (g1ya_G hD β hc0 (gwIsoKP_a1_half hF hc1) q.down.1.2) ?_
  rw [← g1ya_sl_mul, inv_mul_cancel, g1ya_sl_one]

end Act

end GWMemoir
