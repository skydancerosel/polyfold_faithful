import SFT.Filler.NeckContraction
import SFT.Fredholm.FrozenOperator

/-!
# The Cauchy–Riemann operator at a node

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1, §11 and §18.3; Hofer–Wysocki–Zehnder,
*Applications of Polyfold Theory I*, §4.4 and Proposition 4.12.

The target is `ℝ × ℝ^ι` with a smooth family `J(p, ·)` of fields of endomorphisms. A node is the case of a constant loop in
`SFT/Filler`: `q̄(p, t) = b(p)`, `S = 0`, and all constants are admitted. The gluing parameter `a(p)`, `|a(p)| < 1/4`, may be `0`.

* `exists_complexFrame`: a linear map with `J² = -1` is the standard complex structure in suitable linear coordinates; no inner product is used.
* `eq_zero_of_mem_specSet`, `constLoops`: for `S = 0` the number `0` is the only eigenvalue of `-J ∂_t` in `(-2π, 2π)`, and its eigenspace consists of the
  constants.
* `crData`, `neck`: the data at the node. **`isoAt`**: the statement (F), if `J(p, b(p))² = -1` and all weights are less than `2π`.
* **`isFilledVersion_node`**: the filled operator is a filled version of the Cauchy–Riemann operator over the splicing, `a = 0` included.
* **`contraction_node`**: the contraction estimate, with `𝓛_v = linFill`.
* `values_glued`, `values_node`: the values `½ [∂_s w + J(p, w̄) ∂_t w]` on the glued cylinder and on the two half-cylinders.
* `exists_node`: an example.

`J(p, z)² = -1` is used only at `z = b(p)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology MeasureTheory Module Function
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit SFT.Fredholm SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Node

/-! ## 1. A constant complex structure -/

section Frame

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Multiplication by complex numbers for an endomorphism `J` with `J² = -1`: `(a + b i) v = a v + b J v`. -/
@[reducible] def cxModule (J : F →L[ℝ] F) (hJ : ∀ v, J (J v) = -v) : Module ℂ F where
  smul z v := z.re • v + z.im • J v
  one_smul v := by change (1 : ℂ).re • v + (1 : ℂ).im • J v = v; simp
  mul_smul z w v := by
    change (z * w).re • v + (z * w).im • J v = z.re • (w.re • v + w.im • J v) + z.im • J (w.re • v + w.im • J v)
    rw [map_add, map_smul, map_smul, hJ, Complex.mul_re, Complex.mul_im]
    module
  smul_zero z := by change z.re • (0 : F) + z.im • J 0 = 0; simp
  smul_add z u v := by
    change z.re • (u + v) + z.im • J (u + v) = z.re • u + z.im • J u + (z.re • v + z.im • J v)
    rw [map_add]; module
  add_smul z w v := by
    change (z + w).re • v + (z + w).im • J v = z.re • v + z.im • J v + (w.re • v + w.im • J v)
    rw [Complex.add_re, Complex.add_im]; module
  zero_smul v := by change (0 : ℂ).re • v + (0 : ℂ).im • J v = 0; simp

/-- **A linear map with `J² = -1` is the standard complex structure of `ℝ^{2k}` in suitable linear coordinates.** -/
theorem exists_complexFrame (J : F →L[ℝ] F) (hJ : ∀ v, J (J v) = -v) :
    ∃ (k : ℕ) (G : StdE k ≃L[ℝ] F), ∀ v, G ((stdCS k).J v) = J (G v) := by
  let := cxModule J hJ
  have : IsScalarTower ℝ ℂ F := ⟨fun r z v => by
    change (r • z).re • v + (r • z).im • J v = r • (z.re • v + z.im • J v)
    rw [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; module⟩
  have : FiniteDimensional ℂ F := FiniteDimensional.right ℝ ℂ F
  let b := finBasis ℂ F
  let B : Basis (Fin (finrank ℂ F) × Fin 2) ℝ F := (Complex.basisOneI.smulTower b).reindex (Equiv.prodComm _ _)
  have h0 : ∀ i, J (B (i, 0)) = B (i, 1) := fun i => by
    have e1 : B (i, 0) = (1 : ℂ) • b i := by simp [B]
    have e2 : B (i, 1) = Complex.I • b i := by simp [B]
    rw [e1, e2, one_smul]
    change J (b i) = Complex.I.re • b i + Complex.I.im • J (b i)
    simp
  have h1 : ∀ i, J (B (i, 1)) = -B (i, 0) := fun i => by rw [← h0, hJ]
  let G : StdE (finrank ℂ F) ≃ₗ[ℝ] F := (WithLp.linearEquiv 2 ℝ _).trans B.equivFun.symm
  have hG : ∀ v : StdE (finrank ℂ F), G v = ∑ i, (v (i, 0) • B (i, 0) + v (i, 1) • B (i, 1)) := fun v => by
    change B.equivFun.symm (WithLp.linearEquiv 2 ℝ _ v) = _
    rw [Basis.equivFun_symm_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_two _
  refine ⟨finrank ℂ F, G.toContinuousLinearEquiv, fun v => ?_⟩
  change G (stdJ _ v) = J (G v)
  rw [hG, hG, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, h0, h1, stdJ_apply, stdJ_apply]
  simp only [if_true, one_ne_zero, if_false, smul_neg, neg_smul]
  exact add_comm _ _

end Frame

/-! ## 2. The asymptotic operator `-J ∂_t` -/

section Constant

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V}

theorem isSymm_zero : IsSymm (0 : C(S¹, V →L[ℝ] V)) := fun _ u v => by
  change ⟪(0 : V), v⟫ = ⟪u, (0 : V)⟫
  rw [inner_zero_left, inner_zero_right]

theorem isLoopSmooth_zero : IsLoopSmooth (0 : C(S¹, V →L[ℝ] V)) := contDiff_const

/-- **`0` is the only eigenvalue of `-J ∂_t` in `(-2π, 2π)`.** -/
theorem eq_zero_of_mem_specSet {μ : ℝ} (h : μ ∈ specSet (Fredholm.asymOp J 0)) (h2 : |μ| < 2 * Real.pi) : μ = 0 := by
  obtain ⟨u, hu0, hu⟩ := mem_specSet_iff_loop.1 h
  have hu' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (t : S¹)) (μ • J.J (u (t : S¹))) t := fun t => (hu t).congr_deriv (by
    change J.J ((0 : V) + μ • u (t : S¹)) = _
    rw [zero_add, map_smul])
  -- `cos(μt) u - sin(μt) J u` is constant
  have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.cos (μ * t)) (-Real.sin (μ * t) * μ) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul μ).cos
  have hs : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.sin (μ * t)) (Real.cos (μ * t) * μ) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul μ).sin
  have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.cos (μ * t) • u (t : S¹) - Real.sin (μ * t) • J.J (u (t : S¹))) 0 t := fun t => by
    refine (((hc t).smul (hu' t)).sub ((hs t).smul (J.J.hasFDerivAt.comp_hasDerivAt t (hu' t)))).congr_deriv ?_
    change (Real.cos (μ * t) • (μ • J.J (u (t : S¹))) + (-Real.sin (μ * t) * μ) • u (t : S¹)) -
      (Real.sin (μ * t) • J.J (μ • J.J (u (t : S¹))) + (Real.cos (μ * t) * μ) • J.J (u (t : S¹))) = 0
    rw [map_smul, J.sq]; module
  have h4 : ∀ t : ℝ, Real.cos (μ * t) • u (t : S¹) - Real.sin (μ * t) • J.J (u (t : S¹)) = u 0 := fun t => by
    have := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt) (fun t => (h3 t).deriv) t 0
    simpa using this
  have h5 : u 0 ≠ 0 := fun h0 => hu0 (ContinuousMap.ext fun x => by
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      have h6 := h4 t
      rw [h0, sub_eq_zero] at h6
      have h7 : ⟪Real.cos (μ * t) • u (t : S¹), u (t : S¹)⟫ = ⟪Real.sin (μ * t) • J.J (u (t : S¹)), u (t : S¹)⟫ := by rw [h6]
      have h8 : ⟪Real.cos (μ * t) • u (t : S¹), J.J (u (t : S¹))⟫ = ⟪Real.sin (μ * t) • J.J (u (t : S¹)), J.J (u (t : S¹))⟫ := by rw [h6]
      have h9 : ⟪u (t : S¹), J.J (u (t : S¹))⟫ = 0 := by rw [real_inner_comm]; exact J.inner_self_J _
      rw [real_inner_smul_left, real_inner_smul_left, J.inner_self_J, mul_zero] at h7
      rw [real_inner_smul_left, real_inner_smul_left, h9, mul_zero, J.isom] at h8
      have h10 : ⟪u (t : S¹), u (t : S¹)⟫ = 0 := by
        have := Real.sin_sq_add_cos_sq (μ * t)
        linear_combination (-⟪u (t : S¹), u (t : S¹)⟫) * this + Real.cos (μ * t) * h7 - Real.sin (μ * t) * h8
      exact inner_self_eq_zero.1 h10)
  have h6 := h4 1
  rw [show ((1 : ℝ) : S¹) = 0 from AddCircle.coe_period 1, mul_one] at h6
  have h7 : ⟪Real.cos μ • u 0 - Real.sin μ • J.J (u 0), u 0⟫ = ⟪u 0, u 0⟫ := by rw [h6]
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, J.inner_self_J, mul_zero, sub_zero] at h7
  have h8 : Real.cos μ = 1 := mul_right_cancel₀ (inner_self_eq_zero.not.2 h5) (h7.trans (one_mul _).symm)
  have h9 := abs_lt.1 h2
  exact (Real.cos_eq_one_iff_of_lt_of_lt h9.1 h9.2).1 h8

/-- The kernel of `-J ∂_t` consists of the constant loops. -/
theorem mem_kerLoops_iff {k : C(S¹, V)} : k ∈ kerLoops J 0 ↔ ∃ z, ∀ x, k x = z := by
  rw [mem_kerLoops]
  have e : ∀ t : ℝ, J.J ((0 : C(S¹, V →L[ℝ] V)) (t : S¹) (k (t : S¹)) + (0 : ℝ) • k (t : S¹)) = 0 := fun t => by
    change J.J ((0 : V) + (0 : ℝ) • k (t : S¹)) = 0
    rw [zero_smul, add_zero, map_zero]
  constructor
  · intro h
    have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => k (t : S¹)) 0 t := fun t => (h t).congr_deriv (e t)
    refine ⟨k 0, fun x => ?_⟩
    induction x using QuotientAddGroup.induction_on with
    | H t => exact is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
  · rintro ⟨z, hz⟩ t
    refine HasDerivAt.congr_deriv ?_ (e t).symm
    simp only [hz]; exact hasDerivAt_const t z

variable (J) in
/-- The constant loops. -/
def constLoops : V ≃ₗ[ℝ] kerLoops J 0 :=
  LinearEquiv.ofBijective
    { toFun := fun z => ⟨ContinuousMap.const _ z, mem_kerLoops_iff.2 ⟨z, fun _ => rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun z w h => congrArg (fun k : kerLoops J 0 => (k : C(S¹, V)) 0) h, fun k => by
      obtain ⟨z, hz⟩ := mem_kerLoops_iff.1 k.2
      exact ⟨z, Subtype.ext (ContinuousMap.ext fun x => (hz x).symm)⟩⟩

lemma constLoops_apply (z : V) (x : S¹) : (constLoops J z : C(S¹, V)) x = z := rfl

end Constant

/-! ## 3. The statement (F) at a node -/

section Data

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The data at a node**: a smooth family `J(p, ·)` of fields of endomorphisms and the values `b(p)` at the node of the center maps. -/
def crData {J : P × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ J) {b : P → ι → ℝ} (hb : ContDiff ℝ ∞ b) : CRData P ι where
  J := J
  q x := b x.1
  smooth_J := hJ
  smooth_q := hb.comp contDiff_fst
  periodic _ _ := rfl

variable {J : P × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ J) {b : P → ι → ℝ} (hb : ContDiff ℝ ∞ b)

lemma crData_qt (x : P × ℝ) : (crData hJ hb).qt x = 0 := by
  have h := (crData hJ hb).hasDerivAt_q x.1 x.2
  exact h.unique (hasDerivAt_const x.2 (b x.1))

/-- The constant maps are solutions. -/
lemma isHol_crData (p : P) : (crData hJ hb).IsHol 0 p := fun t => by
  rw [crData_qt]
  change (0 : SFT.Orbit.Tgt ι) + _ = 0
  rw [zero_add]; exact map_zero _

lemma matching_crData (p : P) (ϑ : ℝ) : Matching (crData hJ hb) (crData hJ hb) p ϑ := ⟨fun _ => rfl, fun _ => rfl⟩

lemma entry_zero (i j : Option ι) : entry (0 : SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι) i j = 0 := by
  change (vecE ι).symm 0 i = 0; rw [map_zero]; rfl

lemma app_crMatJ (D : CRData P ι) (p : P) (t : ℝ) (x : Option ι → ℝ) :
    (crMatJ D).app p t x = (vecE ι).symm (D.J (p, D.q (p, t)) (vecE ι x)) := funext fun i => (entry_sum _ x i).symm

/-- **The coefficients of the filler at a node**: `J(p, b(p))`, `S = 0`, the constants `X = Y = 1`, and the gluing parameter `a(p)`. -/
def neck {a : P → ℂ} {O : Set P} (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O) (ha4 : ∀ p ∈ O, ‖a p‖ < 1 / 4) :
    NeckData P (Option ι) (Option ι) where
  a := a
  D := O
  isOpen_D := hO
  smooth_a := ha
  C := univ
  small := ha4
  Jx := crMatJ (crData hJ hb)
  Jy := crMatJ (crData hJ hb)
  Sx := constMat P 0
  Sy := constMat P 0
  Xx := constMat P (1 : Matrix (Option ι) (Option ι) ℝ)
  Xy := constMat P (1 : Matrix (Option ι) (Option ι) ℝ)
  Yx := constMat P (1 : Matrix (Option ι) (Option ι) ℝ)
  Yy := constMat P (1 : Matrix (Option ι) (Option ι) ℝ)
  match_J _ _ _ _ _ _ := rfl
  match_S _ _ _ _ _ _ := rfl
  match_X _ _ _ _ _ _ := rfl
  match_Y _ _ _ _ _ _ := rfl
  dual _ _ _ i j := by
    have h : ∑ l, (1 : Matrix (Option ι) (Option ι) ℝ) i l * (1 : Matrix (Option ι) (Option ι) ℝ) l j = if i = j then 1 else 0 := by
      rw [← Matrix.mul_apply, one_mul, Matrix.one_apply]
    simp only [constMat, h]
    simp

variable {a : P → ℂ} {O : Set P} (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O) (ha4 : ∀ p ∈ O, ‖a p‖ < 1 / 4)
  {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The statement (F) at a node**: `∂_s + J(p, b(p)) ∂_t` is an isomorphism, on every level, from the maps on the infinite cylinder with
antipodal asymptotic constants onto the maps without constants, if `J(p, b(p))² = -1` and all weights are less than `2π`. No relation of
`J(p, b(p))` with an inner product is assumed. -/
theorem isoAt (h2 : ∀ m, δ m < 2 * Real.pi) {p : P} (hp : ∀ v, J (p, b p) (J (p, b p) v) = -v) :
    (neck hJ hb hO ha ha4).IsoAt hℓ δ h0.le hmono hβ p := fun m => by
  have hd : 0 < δ m := h0.trans_le (hmono.monotone (Nat.zero_le m))
  obtain ⟨k, G, hG⟩ := exists_complexFrame (J (p, b p)) hp
  let G' : StdE k ≃L[ℝ] (Option ι → ℝ) := G.trans (vecE ι).symm
  obtain ⟨F, hF⟩ := Fredholm.exists_frame (V := StdE k) (ι := Option ι) (G := fun _ => (G' : StdE k →L[ℝ] (Option ι → ℝ))) contDiff_const (fun _ => rfl)
    fun _ => G'.injective
  let e : Basis (Option ι) ℝ (kerLoops (stdCS k) 0) := ((Pi.basisFun ℝ (Option ι)).map G'.symm.toLinearEquiv).map (constLoops (stdCS k))
  have he : ∀ j (x : S¹), (e j : C(S¹, StdE k)) x = G'.symm (Pi.single j 1) := fun j x => by
    change ((constLoops (stdCS k)) (G'.symm (Pi.basisFun ℝ (Option ι) j)) : C(S¹, StdE k)) x = _
    rw [constLoops_apply, Pi.basisFun_apply]
  have hGa : ∀ t v, F.G t v = G' v := fun t v => by rw [hF]; rfl
  have hI : F.Intertwines (stdCS k) 0 (fun j => (e j : C(S¹, StdE k))) (neck hJ hb hO ha ha4).Jx (neck hJ hb hO ha ha4).Sx (neck hJ hb hO ha ha4).Xx p 0 := by
    refine ⟨fun t v => ?_, fun t v => ?_, fun t c => ?_⟩
    · rw [hGa, hGa]
      refine (app_crMatJ _ p t _).trans ?_
      change (vecE ι).symm (J (p, b p) (vecE ι ((vecE ι).symm (G v)))) = (vecE ι).symm (G ((stdCS k).J v))
      rw [ContinuousLinearEquiv.apply_symm_apply, hG]
    · have h3 : deriv F.G (t + 0) = 0 := by rw [hF, deriv_const]
      rw [h3]
      refine (congrArg₂ (· + ·) ((app_crMatJ _ p t _).trans ?_) (?_ : _ = (0 : Option ι → ℝ))).trans ((add_zero (0 : Option ι → ℝ)).trans ?_)
      · change (vecE ι).symm (J (p, b p) (vecE ι 0)) = 0
        rw [map_zero, map_zero, map_zero]
      · funext i
        exact Finset.sum_eq_zero fun j _ => zero_mul _
      · exact (map_zero (F.G (t + 0))).symm
    · rw [hGa, map_sum]
      funext i
      have h3 : ∀ j, G' (c j • (e j : C(S¹, StdE k)) ((t + 0 : ℝ) : S¹)) = c j • Pi.single j (1 : ℝ) := fun j => by
        rw [he, map_smul, ContinuousLinearEquiv.apply_symm_apply]
      simp only [h3]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (1 : Matrix (Option ι) (Option ι) ℝ) i j * c j = c j * (Pi.single j (1 : ℝ) : Option ι → ℝ) i
      rw [mul_comm, Matrix.one_apply, Pi.single_apply]
  rw [cylOp_eq_frozenOp]
  exact frozen_bijective hI (fun t y => ⟨G'.symm y, by rw [hGa, ContinuousLinearEquiv.apply_symm_apply]⟩) hℓ hd
    (fun μ hμ hle => eq_zero_of_mem_specSet hμ (hle.trans_lt (h2 m))) isSymm_zero isLoopSmooth_zero hβ

/-! ## 4. The filled Cauchy–Riemann operator -/

/-- **The Cauchy–Riemann operator at the node is a filled version**, `a = 0` included: the section `(p, h) ↦ π̂_{a(p)} 𝐋(a(p), p, h)` over
the splicing `{(p, h) | π_{a(p)} h = h}` of HWZ, for the center maps with the values `b(p)` and `J(p, ·)` with values in `ℝ × ℝ^ι`. The
condition `J(p, b(p))² = -1` is used at the points `p ∈ O` with `a(p) ≠ 0`. -/
theorem isFilledVersion_node (h2 : ∀ m, δ m < 2 * Real.pi) (hJ2 : ∀ p ∈ O, ∀ v, J (p, b p) (J (p, b p) v) = -v)
    {V : Set (P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0)} {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0}
    (hV : IsOpen V) (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))
    (hO0 : (0 : P) ∈ O) (h3 : ((0 : P), h₀) ∈ V)
    (h4 : (neck hJ hb hO ha ha4).projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ 0 0 h₀ = h₀) :
    IsFilledVersion (SpliceFiller.relOpen h₀ (isPartialQuadrant_univ _) hV)
      (((neck hJ hb hO ha ha4).spliceFiller hℓ δ h0 hmono hβ fun p hp _ => isoAt hJ hb hO ha ha4 hℓ h0 hmono hβ h2 (hJ2 p hp.1)).isStrongBundleRetraction
        (isPartialQuadrant_univ _) hV hh)
      (SpliceFiller.zero_mem (mem_univ _) hO0 h3 h4)
      (fun x => (neck hJ hb hO ha ha4).crSec (crData hJ hb) (crData hJ hb) hℓ δ h0 hmono hβ (SpliceFiller.tr h₀ x))
      (((neck hJ hb hO ha ha4).spliceFiller hℓ δ h0 hmono hβ fun p hp _ => isoAt hJ hb hO ha ha4 hℓ h0 hmono hβ h2 (hJ2 p hp.1)).fill
        ((neck hJ hb hO ha ha4).crSec (crData hJ hb) (crData hJ hb) hℓ δ h0 hmono hβ) h₀) :=
  NeckData.isFilledVersion_crSec _ _ _ hℓ δ h0 hmono hβ _ (isPartialQuadrant_univ _) hV hh (mem_univ _) hO0 h3 h4

/-- **The contraction estimate at a node**, at a smooth `h₀`, for `a(0) = 0`: `𝐟(v, k) - 𝐟(v, k') = 𝓛_v(k - k') + e`, `‖e‖_m ≤ ε ‖k - k'‖_m`,
with the family `𝓛_v = linFill` of the linear filled operators. -/
theorem contraction_node (h2 : ∀ m, δ m < 2 * Real.pi) (hJ2 : ∀ p ∈ O, ∀ v, J (p, b p) (J (p, b p) v) = -v)
    {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))
    (hO0 : (0 : P) ∈ O) (ha0 : a 0 = 0) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let N := neck hJ hb hO ha ha4
    let D := crData hJ hb
    let ff := (N.spliceFiller hℓ δ h0 hmono hβ fun p hp _ => isoAt hJ hb hO ha ha4 hℓ h0 hmono hβ h2 (hJ2 p hp.1)).fill (N.crSec D D hℓ δ h0 hmono hβ) h₀
    ∃ r > 0, ∀ v, ‖v‖ < r → ∀ k k' : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m, ‖k‖ < r → ‖k'‖ < r →
      ∃ e : (pairSc ℓ δ h0.le hmono (Option ι)) m, ‖e‖ ≤ ε * ‖k - k'‖ ∧
        ff (v, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m k) - ff (v, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m k') =
          linFill N D D hℓ δ h0 hmono hβ hh v 0 ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m (k - k')) +
            (pairSc ℓ δ h0.le hmono (Option ι)).toBase m e :=
  fill_contraction (neck hJ hb hO ha ha4) (crData hJ hb) (crData hJ hb) hℓ δ h0 hmono hβ hh _ hO0 ha0 m hε

/-! ## 5. The values -/

/-- **The operator at a glued node**, `a ≠ 0`: if `G` is a continuous representative of `⊕_a(h)`, then `⊕̂_a 𝐋(a, p, h) = ½ [∂_s w + J(p, w̄) ∂_t w]`
almost everywhere on the glued cylinder, for `w = (c, b(p)) + G`. -/
theorem values_glued {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) (p : P) (c : ℝ) {m : ℕ} (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
    {G : ℝ × ℝ → SFT.Orbit.Tgt ι} (hG : ContinuousOn G (Ioo 0 (glLength a) ×ˢ Ioo 0 1))
    (hh : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      (modZ (ℓ + 1) δ h0.le hmono (glLength a)).vfn (glueZ (ℓ + 1) δ h0.le hmono hβ (glLength a) (glTwist a) m h) y = G y) :
    let w : ℝ × ℝ → SFT.Orbit.Tgt ι := fun y => (c, b p) + G y
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) → DifferentiableAt ℝ w y ∧
      (modZ ℓ δ h0.le hmono (glLength a)).vfn (glueZ ℓ δ h0.le hmono hβ (glLength a) (glTwist a) m
        (crGlue hℓ δ h0.le hmono hβ (crData hJ hb) (crData hJ hb) a m (p, h))) y =
          (1 / 2 : ℝ) • (fderiv ℝ w y (1, 0) + J (p, (w y).2) (fderiv ℝ w y (0, 1))) := by
  have e : (crData hJ hb).cylMap 0 c p + G = fun y => (c, b p) + G y := funext fun y => by
    change ((0 * y.1 + c, b p) : SFT.Orbit.Tgt ι) + G y = _
    rw [zero_mul, zero_add]
  have h1 := glueZ_crGlue hℓ hβ ha ha' (matching_crData hJ hb p _) (isHol_crData hJ hb p) c h hG hh
  rw [e] at h1
  exact h1

/-- **The operator at the node**, `a = 0`: on each of the two half-cylinders it is `½ [∂_s w + J(p, w̄) ∂_t w]` for `w = (c, b(p)) + h^x` and
`w = (c, b(p)) + h^y`. -/
theorem values_node (p : P) (c : ℝ) {m : ℕ} (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) {Gx Gy : ℝ × ℝ → SFT.Orbit.Tgt ι}
    (hGx : ContinuousOn Gx (Ioi 0 ×ˢ Ioo 0 1)) (hGy : ContinuousOn Gy (Iio 0 ×ˢ Ioo 0 1))
    (hhx : ∀ᵐ y ∂cyl, y.1 ∈ Ioi (0 : ℝ) → (SFT.Orbit.modP (ℓ + 1) δ h0.le hmono).vfn h.1 y = Gx y)
    (hhy : ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → (SFT.Orbit.modN (ℓ + 1) δ h0.le hmono).vfn h.2 y = Gy y) :
    let wx : ℝ × ℝ → SFT.Orbit.Tgt ι := fun y => (c, b p) + Gx y
    let wy : ℝ × ℝ → SFT.Orbit.Tgt ι := fun y => (c, b p) + Gy y
    let L := crGlue hℓ δ h0.le hmono hβ (crData hJ hb) (crData hJ hb) 0 m (p, h)
    (∀ᵐ y ∂cyl, y.1 ∈ Ioi (0 : ℝ) → DifferentiableAt ℝ wx y ∧ (SFT.Orbit.modP ℓ δ h0.le hmono).vfn (m := m) L.1 y =
      (1 / 2 : ℝ) • (fderiv ℝ wx y (1, 0) + J (p, (wx y).2) (fderiv ℝ wx y (0, 1)))) ∧
    ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → DifferentiableAt ℝ wy y ∧ (SFT.Orbit.modN ℓ δ h0.le hmono).vfn (m := m) L.2 y =
      (1 / 2 : ℝ) • (fderiv ℝ wy y (1, 0) + J (p, (wy y).2) (fderiv ℝ wy y (0, 1))) := by
  intro wx wy L
  have e : ∀ G : ℝ × ℝ → SFT.Orbit.Tgt ι, (fun y : ℝ × ℝ => ((0 * y.1 + c, (crData hJ hb).q (p, y.2)) : SFT.Orbit.Tgt ι) + G y) =
      fun y => (c, b p) + G y := fun G => funext fun y => by
    change ((0 * y.1 + c, b p) : SFT.Orbit.Tgt ι) + G y = _
    rw [zero_mul, zero_add]
  have h1 := (crData hJ hb).crLvl_eq_dbar (dpP hℓ δ h0.le hmono) (isHol_crData hJ hb p) c h.1 hGx hhx
  have h2 := (crData hJ hb).crLvl_eq_dbar (dpN hℓ δ h0.le hmono) (isHol_crData hJ hb p) c h.2 hGy hhy
  simp only [e] at h1 h2
  have h3 : L = _ := crGlue_zero hℓ δ h0.le hmono hβ (crData hJ hb) (crData hJ hb) m p h
  rw [h3]
  exact ⟨h1, h2⟩

end Data

/-! ## 6. An example -/

section Example

/-- `J(r, x) = (-x, r)` on `ℝ × ℝ`. -/
def exJ : SFT.Orbit.Tgt (Fin 1) →L[ℝ] SFT.Orbit.Tgt (Fin 1) :=
  (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))).prod
    (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ))

lemma exJ_sq (v : SFT.Orbit.Tgt (Fin 1)) : exJ (exJ v) = -v := by
  refine Prod.ext rfl (funext fun i => ?_)
  rw [Subsingleton.elim i 0]; rfl

/-- The weights `π (1 - 1/(m+2))`. -/
def exδ (m : ℕ) : ℝ := Real.pi * (1 - 1 / ((m : ℝ) + 2))

lemma exδ_mono : StrictMono exδ := fun m n hmn => by
  have h1 : (m : ℝ) < n := by exact_mod_cast hmn
  have h2 : 1 / ((n : ℝ) + 2) < 1 / ((m : ℝ) + 2) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos

lemma exδ_pos : 0 < exδ 0 := by
  have h : exδ 0 = Real.pi * (1 / 2) := by rw [exδ]; norm_num
  rw [h]; have := Real.pi_pos; positivity

lemma exδ_lt (m : ℕ) : exδ m < 2 * Real.pi := by
  have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  have := Real.pi_pos
  unfold exδ; nlinarith

/-- **The assumptions have an example**: `ℝ × ℝ` with the constant `J(r, x) = (-x, r)`, `b = 0`, and the gluing parameter `a(p) = p`, `|p| < 1/4`; the
statement (F) holds for all `p`. -/
theorem exists_node (ℓ : ℕ) (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) (p : ℂ) :
    (neck (P := ℂ) (ι := Fin 1) (J := fun _ => exJ) contDiff_const (b := fun _ => 0) contDiff_const Metric.isOpen_ball (a := id) contDiffOn_id
      (fun p (hp : p ∈ Metric.ball (0 : ℂ) (1 / 4)) => mem_ball_zero_iff.1 hp)).IsoAt hℓ exδ exδ_pos.le exδ_mono hβ p :=
  isoAt (P := ℂ) (ι := Fin 1) (J := fun _ => exJ) contDiff_const (b := fun _ => 0) contDiff_const _ _ _ hℓ exδ_pos exδ_mono hβ exδ_lt exJ_sq

end Example

end SFT.Node
