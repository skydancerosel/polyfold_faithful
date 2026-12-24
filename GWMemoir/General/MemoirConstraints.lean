import GWMemoir.General.OrientationTangentSlices

/-!
# The constraints along `w` and the complex structures of the tangent spaces

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Appendix 5.11: Definitions 5.43, 5.44 and 5.48, Remark 5.49, Propositions 5.45, 5.53 and 5.54.

Let `D` be good data at a stable map with the map `u` on a surface without nodes, `p = (v, η₀)` a point of the family, and
`w = exp_u(η₀) : (S, j(v)) → Q`.  The points `z` of the stabilization are called `Σ` here and `Ξ` in the memoir.  The memoir uses
the operators `L(e, ζ)` on `E ⊕ H³_H`, where `H³_H = {ζ | ζ(z) ∈ H_z, z ∈ Ξ}` for complements `H_z` of the planes `W_z = im T_z w`.
The orientation `o_L` of `det L` is characterized in Proposition 5.45 by two requirements:

1. it is continuous along paths of such operators, where also the complements `H_z` move;
2. it is the complex orientation if the spaces `H_z` are invariant under `J` and `L` is complex linear.

**The sections along `w`.**  A section `η` along `u` corresponds to the section `D₂exp(η₀) η` along `w`; `GoodData.evAt` is its value at
`z ∈ Σ`.  In these terms the tangent space of the family at `p` is `E ⊕ E_u`, where `E_u = H³_H` for the constraints
`H_z = D₂exp(η₀(z)) H_{u(z)}` (`GoodData.movedConstr`, `GoodData.exists_incE_of_moved`).

**From `H` to `H'`.**  Let `H'_z` be other complements of the planes `W_z`, and let `N` be a `(Ξ, ∅)`-subspace (Definition 5.48),
that is, a space of sections with values in `W_z` for which the evaluation `N → ⊕ W_z` is an isomorphism.  Then `H³ = N ⊕ H³_K` for
all complements `K` (Remark 5.49), and the projection along `N` is an isomorphism `H³_H ≅ H³_{H'}` (`XiSubspace.proj`).  If `H_t` is a path
of complements from `H` to `H'` (the complements of `W_z` form an affine space), the projections along `N` carry an operator on
`E ⊕ H³_{H'}` to operators on the spaces `E ⊕ H³_{H_t}`, and to an operator on `E ⊕ H³_H` for the last one.  So the continuation in (1)
from `H'` to `H` is the transport along this projection.

**The structure `J_{H'}`.**  If `H'` is invariant under `J`, the space `E ⊕ H³_{H'}` has the complex structure `(e, ζ) ↦ (i e, J(w) ζ)`.
The structure `PosConstraints.tangentJ` of the tangent space at `p` is this structure, carried to `E ⊕ H³_H` by the projection along
`N`.  The theorem `PosConstraints.etaJ_spec` says so without formulas for the projections: if `η = n + ζ` with `n ∈ N`, `ζ ∈ H³_{H'}`, then
`J_{H'} η = n' + J(w) ζ` with `n' ∈ N`.

**The orientation of `H'_z ⊕ T_z S`.**  In `PosConstraints` the isomorphisms `H'_z ⊕ T_z S → T_{w(z)}Q` are required to preserve the
orientations.  This is the convention of Proposition 5.53, where the orientation of `N` is the one of `⊕ T_z S`.  The requirement (2) for
every `J`-invariant complement, without the condition on the orientation, does not hold as we read it: in `ℂ²` the plane
`W = {(z, c z̄)}`, `0 < c < 1`, is symplectic, and `H = ℂ × 0` is a complex complement of `W`, but `H ⊕ ℂ → ℂ²` reverses the
orientations (`invariantComplement_reverses`).  There is another complex complement `H'` with the right orientation
(`exists_posComplement_of_form`), and `H` and `H'` are joined by a path of complements.  The complex orientations for `H` and for `H'` are
opposite to each other after the continuation along this path, so (1) and (2) cannot both hold for `H` and `H'`.  If `W_z` is
symplectic with the orientation given by `ω` and invariant under `J`, as for a pseudoholomorphic map, the condition is satisfied by all
invariant complements.

## Main results

* `exists_posComplement_of_form`, `exists_posComplement_of_independent`: complements which are invariant under `J` and have the right
  orientation; `invariantComplement_reverses`: the example;
* `GoodData.PosConstraints`: the constraints `H'`; `GoodData.XiSubspace`: the subspaces `N`;
* `GoodData.PosConstraints.tangentJ`: the structure `J_{H'}`; `etaJ_spec`, `tangentJ_sq`;
* `GoodData.PosConstraints.tangentJ_eq_of_ker`, `finitePart_tangentJ`, **`preservesRay_partJ`**: the structure `J_{H'}` agrees with the
  structure `J_p` of the chart on the sections which vanish on `Σ`, and both define the same orientation of the finite-dimensional part;
* **`GoodData.nonempty_posConstraints_of_symplectic`**, `nonempty_posConstraints_zero`: constraints `H'` exist if `Σ` is a stab-set for
  `w`, and at the centre of every chart; `nonempty_xiSubspace`: subspaces `N` exist.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir.General

/-! ## 1. Invariant complements with the right orientation -/

section LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {S : Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
  {J : Module.End ℝ V} {j : Module.End ℝ S}

/-- The multiplication by `i` on `ℂ`. -/
def complexI : Module.End ℝ ℂ := (LinearMap.lsmul ℂ ℂ Complex.I).restrictScalars ℝ

lemma complexI_apply (z : ℂ) : complexI z = Complex.I * z := rfl

lemma complexI_sq : complexI * complexI = -1 := LinearMap.ext fun v => by
  change Complex.I * (Complex.I * v) = -v
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- The restriction of a complex structure to an invariant subspace. -/
def subJ (J : Module.End ℝ V) (H : Submodule ℝ V) (hH : ∀ v ∈ H, J v ∈ H) : Module.End ℝ ↥H :=
  J.restrict hH

lemma subJ_coe (H : Submodule ℝ V) (hH : ∀ v ∈ H, J v ∈ H) (v : ↥H) : (subJ J H hH v : V) = J v := rfl

lemma subJ_sq (hJ : J * J = -1) (H : Submodule ℝ V) (hH : ∀ v ∈ H, J v ∈ H) :
    subJ J H hH * subJ J H hH = -1 := LinearMap.ext fun v => Subtype.ext (p1orc_J_J hJ (v : V))

/-- The map `(h, x) ↦ h + A x` of `H ⊕ S` is an isomorphism if `H` is a complement of the image of `A`. -/
private lemma exists_sumEquiv {A : S →ₗ[ℝ] V} (hA : Injective A) {H : Submodule ℝ V}
    (hc : IsCompl (LinearMap.range A) H) :
    ∃ N : (↥H × S) ≃ₗ[ℝ] V, ∀ h x, N (h, x) = (h : V) + A x := by
  let e : S ≃ₗ[ℝ] LinearMap.range A := LinearEquiv.ofInjective A hA
  exact ⟨((LinearEquiv.refl ℝ _).prodCongr e).trans (Submodule.prodEquivOfIsCompl _ _ hc.symm), fun h x =>
    Submodule.coe_prodEquivOfIsCompl' _ _ hc.symm (h, e x)⟩

/-- **Complements from complex linear functionals.**  Let `l : V → ℂ` be complex linear and let `l ∘ A : S → ℂ` be an
isomorphism which preserves the orientations.  Then `ker l` is a `J`-invariant complement of the image of `A`, and
`ker l ⊕ S → V` preserves the orientations. -/
theorem exists_posComplement_of_functional (hJ : J * J = -1) (hj : j * j = -1) {A : S →ₗ[ℝ] V} {l : V →ₗ[ℝ] ℂ}
    (hl : ∀ v, l (J v) = Complex.I * l v) {B : S ≃ₗ[ℝ] ℂ} (hB : ∀ x, B x = l (A x))
    (hBp : PreservesRay hj complexI_sq B) :
    ∃ (H : Submodule ℝ V) (hH : ∀ v ∈ H, J v ∈ H), IsCompl (LinearMap.range A) H ∧
      ∃ N : (↥H × S) ≃ₗ[ℝ] V, (∀ h x, N (h, x) = (h : V) + A x) ∧
        PreservesRay (prodJ_sq (subJ_sq hJ H hH) hj) hJ N := by
  have hA : Injective A := fun x y h => B.injective (by rw [hB, hB, h])
  let H := LinearMap.ker l
  have hH : ∀ v ∈ H, J v ∈ H := fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hl, hv, mul_zero]
  have hc : IsCompl (LinearMap.range A) H := by
    refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)⟩
    · rintro _ ⟨x, rfl⟩ hx
      have h1 : B x = 0 := by rw [hB]; exact hx
      rw [B.map_eq_zero_iff.1 h1, map_zero]
    · have h1 : v - A (B.symm (l v)) ∈ H := by
        rw [LinearMap.mem_ker, map_sub, ← hB, LinearEquiv.apply_symm_apply, sub_self]
      exact Submodule.mem_sup.2 ⟨_, ⟨_, rfl⟩, _, h1, by abel⟩
  obtain ⟨N, hN⟩ := exists_sumEquiv hA hc
  refine ⟨H, hH, hc, N, hN, ?_⟩
  -- the complex linear section of `l`
  let e : V := A (B.symm 1)
  have he : l e = 1 := by rw [← hB, LinearEquiv.apply_symm_apply]
  let s : ℂ →ₗ[ℝ] V := Complex.reLm.smulRight e + Complex.imLm.smulRight (J e)
  have hs : ∀ z, s z = z.re • e + z.im • J e := fun z => rfl
  have hls : ∀ z, l (s z) = z := fun z => by
    rw [hs, map_add, map_smul, map_smul, hl, he, Complex.real_smul, Complex.real_smul, mul_one, mul_one,
      Complex.re_add_im]
  have hsJ : ∀ z, s (complexI z) = J (s z) := fun z => by
    rw [hs, hs, map_add, map_smul, map_smul, p1orc_J_J hJ, complexI_apply]
    simp; abel
  let P₀ : (ℂ × ↥H) ≃ₗ[ℝ] V :=
    { toFun := fun w => s w.1 + w.2
      map_add' := fun w w' => by simp; abel
      map_smul' := fun r w => by
        change s (r • w.1) + r • (w.2 : V) = r • (s w.1 + w.2)
        rw [map_smul, smul_add]
      invFun := fun v => (l v, ⟨v - s (l v), by rw [LinearMap.mem_ker, map_sub, hls, sub_self]⟩)
      left_inv := fun w => by
        have h1 : l (w.2 : V) = 0 := w.2.2
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change l (s w.1 + w.2) = w.1
          rw [map_add, hls, h1, add_zero]
        · change s w.1 + w.2 - s (l (s w.1 + w.2)) = w.2
          rw [map_add, hls, h1, add_zero, add_sub_cancel_left]
      right_inv := fun v => by
        change s (l v) + (v - s (l v)) = v
        abel }
  have hP₀ : PreservesRay (prodJ_sq complexI_sq (subJ_sq hJ H hH)) hJ P₀ :=
    PreservesRay.of_linear _ _ _ fun w => by
      change s (complexI w.1) + J w.2 = J (s w.1 + w.2)
      rw [hsJ, map_add]
  let t : S →ₗ[ℝ] ↥H := (A - s ∘ₗ l ∘ₗ A).codRestrict H fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hls]
    exact sub_self _
  have ht : ∀ x, (t x : V) = A x - s (l (A x)) := fun x => rfl
  have h2 : PreservesRay (subJ_sq hJ H hH) (subJ_sq hJ H hH) (LinearEquiv.refl ℝ ↥H) :=
    PreservesRay.of_linear _ _ _ fun _ => rfl
  have h3 : PreservesRay (prodJ_sq hj (subJ_sq hJ H hH)) (prodJ_sq complexI_sq (subJ_sq hJ H hH))
      (B.prodCongr (LinearEquiv.refl ℝ ↥H)) := (preservesRay_prod_iff h2).2 hBp
  have h4 : PreservesRay (prodJ_sq (subJ_sq hJ H hH) hj) (prodJ_sq hj (subJ_sq hJ H hH))
      (LinearEquiv.prodComm ℝ ↥H S) := PreservesRay.of_linear _ _ _ fun _ => rfl
  have h5 := ((h4.trans (preservesRay_shearRight (hJ := hj) (hI := subJ_sq hJ H hH) t)).trans h3).trans hP₀
  have e1 : N = (((LinearEquiv.prodComm ℝ ↥H S).trans (shearRight t)).trans
      (B.prodCongr (LinearEquiv.refl ℝ ↥H))).trans P₀ := LinearEquiv.ext fun w => by
    obtain ⟨h, x⟩ := w
    rw [hN]
    change (h : V) + A x = s (B x) + ((h + t x : ↥H) : V)
    rw [Submodule.coe_add, ht, hB]; abel
  rw [e1]; exact h5

/-- A map of a plane to `ℂ` preserves the orientations if it does so for one pair `x, j x`. -/
theorem exists_preservesRay_complex (hj : j * j = -1) (hS : finrank ℝ S = 2) (B : S →ₗ[ℝ] ℂ) {x : S}
    (hx : 0 < (B x).re * (B (j x)).im - (B x).im * (B (j x)).re) :
    ∃ B' : S ≃ₗ[ℝ] ℂ, (∀ y, B' y = B y) ∧ PreservesRay hj complexI_sq B' := by
  let om : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun z w => z.re * w.im - z.im * w.re) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
  have hom : ∀ z w, om z w = z.re * w.im - z.im * w.re := fun _ _ => rfl
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hli : LinearIndependent ℝ ![x, j x] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have e1 : a • j x + b • -x = 0 := by
      rw [← p1orc_J_J hj, ← map_smul, ← map_smul, ← map_add, hab, map_zero]
    have e2 : (a * a + b * b) • x = 0 := by
      have : (a * a + b * b) • x = a • (a • x + b • j x) - b • (a • j x + b • -x) := by module
      rw [this, hab, e1, smul_zero, smul_zero, sub_zero]
    have e3 := (smul_eq_zero.1 e2).resolve_right hx0
    exact ⟨by nlinarith [mul_self_nonneg a, mul_self_nonneg b], by nlinarith [mul_self_nonneg a, mul_self_nonneg b]⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [hS, Fintype.card_fin])
  have hb0 : b 0 = x := by simp [b]
  have hb1 : b 1 = j x := by simp [b]
  have key : ∀ y, y ≠ 0 → 0 < om (B y) (B (j y)) := fun y hy => by
    set s := b.repr y 0 with hs
    set t := b.repr y 1 with ht
    have e : y = s • x + t • j x := by
      conv_lhs => rw [← b.sum_repr y, Fin.sum_univ_two, hb0, hb1]
    have e' : j y = s • j x + t • -x := by rw [e, map_add, map_smul, map_smul, p1orc_J_J hj]
    have hst : 0 < s * s + t * t := by
      rcases eq_or_ne s 0 with h | h
      · rcases eq_or_ne t 0 with h' | h'
        · exact (hy (by rw [e, h, h', zero_smul, zero_smul, add_zero])).elim
        · nlinarith [mul_self_pos.2 h', mul_self_nonneg s]
      · nlinarith [mul_self_pos.2 h, mul_self_nonneg t]
    have : om (B y) (B (j y)) = (s * s + t * t) * ((B x).re * (B (j x)).im - (B x).im * (B (j x)).re) := by
      rw [e', e, hom]; simp; ring
    rw [this]; exact mul_pos hst hx
  have hinj : Injective B := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    by_contra h
    have := key y h
    rw [hy, map_zero, LinearMap.zero_apply] at this
    exact lt_irrefl _ this
  let B' : S ≃ₗ[ℝ] ℂ := LinearMap.linearEquivOfInjective B hinj (by rw [hS, Complex.finrank_real_complex])
  refine ⟨B', fun y => rfl, preservesRay_of_form hj complexI_sq hS B' om (fun v w => by rw [hom, hom]; ring) key
    fun v hv => ?_⟩
  rw [hom, complexI_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have := Complex.normSq_pos.2 hv
  rw [Complex.normSq_apply] at this
  linarith

/-- **Complements of symplectic planes**: if `ω(A x, A j x) > 0` for one `x` and `J` is tame, the image of `A` has a
`J`-invariant complement `H` with `H ⊕ S → V` orientation preserving. -/
theorem exists_posComplement_of_form (hJ : J * J = -1) (hj : j * j = -1) (hS : finrank ℝ S = 2) (A : S →ₗ[ℝ] V)
    (om : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h0 : ∀ v w, om v w = -om w v) (h2 : ∀ v, v ≠ 0 → 0 < om v (J v)) {x : S}
    (h1 : 0 < om (A x) (A (j x))) :
    ∃ (H : Submodule ℝ V) (hH : ∀ v ∈ H, J v ∈ H), IsCompl (LinearMap.range A) H ∧
      ∃ N : (↥H × S) ≃ₗ[ℝ] V, (∀ h x, N (h, x) = (h : V) + A x) ∧
        PreservesRay (prodJ_sq (subJ_sq hJ H hH) hj) hJ N := by
  have hAx : A x ≠ 0 := by intro h; rw [h, map_zero, LinearMap.zero_apply] at h1; exact lt_irrefl _ h1
  let l₁ : V →ₗ[ℝ] ℝ := om.flip (A x)
  have hl₁ : ∀ v, l₁ v = om v (A x) := fun _ => rfl
  let l : V →ₗ[ℝ] ℂ := l₁.smulRight (1 : ℂ) - (l₁ ∘ₗ J).smulRight Complex.I
  have hl : ∀ v, l v = (om v (A x) : ℂ) - (om (J v) (A x) : ℂ) * Complex.I := fun v => by
    change l₁ v • (1 : ℂ) - l₁ (J v) • Complex.I = _
    rw [hl₁, hl₁, Complex.real_smul, Complex.real_smul, mul_one]
  have h00 : om (A x) (A x) = 0 := by have := h0 (A x) (A x); linarith
  obtain ⟨B, hB, hBp⟩ := exists_preservesRay_complex hj hS (l ∘ₗ A) (x := x) (by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hl, hl, h00]
    have e1 := h0 (A (j x)) (A x)
    have e2 := h0 (J (A x)) (A x)
    have e3 := h2 _ hAx
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [e1, e2]
    have := mul_pos e3 h1
    linarith)
  refine exists_posComplement_of_functional hJ hj (l := l) (fun v => ?_) hB hBp
  rw [hl, hl, p1orc_J_J hJ, map_neg, LinearMap.neg_apply, mul_sub]
  have := Complex.I_mul_I
  push_cast
  linear_combination (om (J v) (A x) : ℂ) * this

/-- **Complements of planes which are not complex**: if `A x` and `A j x` are linearly independent over `ℂ`, the
image of `A` has a `J`-invariant complement `H` with `H ⊕ S → V` orientation preserving. -/
theorem exists_posComplement_of_independent (hJ : J * J = -1) (hj : j * j = -1) (hS : finrank ℝ S = 2)
    (A : S →ₗ[ℝ] V) {x : S} (h0 : A x ≠ 0) (h1 : A (j x) ∉ Submodule.span ℝ {A x, J (A x)}) :
    ∃ (H : Submodule ℝ V) (hH : ∀ v ∈ H, J v ∈ H), IsCompl (LinearMap.range A) H ∧
      ∃ N : (↥H × S) ≃ₗ[ℝ] V, (∀ h x, N (h, x) = (h : V) + A x) ∧
        PreservesRay (prodJ_sq (subJ_sq hJ H hH) hj) hJ N := by
  let _ := p1orcMod J hJ
  have := p1orc_isScalarTower J hJ
  have hI : ∀ (z : ℂ) (v : V), (z • v : V) = z.re • v + z.im • J v := fun z v => p1orcAlg_apply J hJ z v
  have hli : LinearIndependent ℂ ![A x, A (j x)] := by
    rw [LinearIndependent.pair_iff' h0]
    intro z hz
    refine h1 (Submodule.mem_span_pair.2 ⟨z.re, z.im, ?_⟩)
    rw [← hz, hI]
  let g : Submodule.span ℂ (range ![A x, A (j x)]) →ₗ[ℂ] ℂ :=
    (Basis.span hli).constr ℂ ![1, Complex.I]
  obtain ⟨f, hf⟩ := LinearMap.exists_extend g
  have hfi : ∀ i, f (![A x, A (j x)] i) = ![1, Complex.I] i := fun i => by
    have h2 := congrArg (fun T => T (Basis.span hli i)) hf
    simp only [g, LinearMap.comp_apply, Basis.constr_basis, Submodule.subtype_apply] at h2
    rw [← h2, Basis.span_apply]
  let l : V →ₗ[ℝ] ℂ := f.restrictScalars ℝ
  have hl : ∀ v, l (J v) = Complex.I * l v := fun v => by
    have h3 : J v = (Complex.I • v : V) := by rw [hI]; simp
    change f (J v) = _
    rw [h3, map_smul]; rfl
  obtain ⟨B, hB, hBp⟩ := exists_preservesRay_complex hj hS (l ∘ₗ A) (x := x) (by
    have e0 : l (A x) = 1 := hfi 0
    have e1 : l (A (j x)) = Complex.I := hfi 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, e0, e1]
    simp)
  exact exists_posComplement_of_functional hJ hj hl hB hBp

/-- **Products**: if `A × B` and `A` preserve the orientations, so does `B`. -/
theorem PreservesRay.snd_of_prod {V' S' : Type*} [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V']
    [AddCommGroup S'] [Module ℝ S'] [FiniteDimensional ℝ S'] {J' : Module.End ℝ V'} {j' : Module.End ℝ S'}
    {hJ : J * J = -1} {hj : j * j = -1} {hJ' : J' * J' = -1} {hj' : j' * j' = -1} {A : V ≃ₗ[ℝ] V'} {B : S ≃ₗ[ℝ] S'}
    (h : PreservesRay (prodJ_sq hJ hj) (prodJ_sq hJ' hj') (A.prodCongr B)) (hA : PreservesRay hJ hJ' A) :
    PreservesRay hj hj' B := by
  have h1 := ((PreservesRay.of_linear (prodJ_sq hj hJ) (prodJ_sq hJ hj)
    (LinearEquiv.prodComm ℝ S V) fun _ => rfl).trans h).trans
      (PreservesRay.of_linear (prodJ_sq hJ' hj') (prodJ_sq hj' hJ') (LinearEquiv.prodComm ℝ V' S') fun _ => rfl)
  have h2 : ((LinearEquiv.prodComm ℝ S V).trans (A.prodCongr B)).trans (LinearEquiv.prodComm ℝ V' S') =
      B.prodCongr A := LinearEquiv.ext fun _ => rfl
  rw [h2] at h1
  exact (preservesRay_prod_iff hA).1 h1

private lemma reverses_aux {c : ℝ} (h0 : 0 < c) {hj : j * j = -1} (e : S ≃ₗ[ℝ] ℂ) (he : ∀ v, e (j v) = complexI (e v))
    {N : (S × ℂ) ≃ₗ[ℝ] ℂ × ℂ} (hN : ∀ h z, N (h, z) = (e h + z, c * (starRingEnd ℂ) z)) :
    ¬ PreservesRay (prodJ_sq hj complexI_sq) (prodJ_sq complexI_sq complexI_sq) N := by
  intro hP
  obtain ⟨K, hK⟩ : ∃ K : ℂ ≃ₗ[ℝ] ℂ, ∀ z, K z = c * (starRingEnd ℂ) z :=
    ⟨Complex.conjAe.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ ℂ c h0.ne'), fun z => Complex.real_smul⟩
  have h3 : N.trans (shearLeft (K.symm : ℂ →ₗ[ℝ] ℂ)).symm = e.prodCongr K := by
    refine LinearEquiv.ext fun w => ?_
    obtain ⟨h, z⟩ := w
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, hN]
    change _ = (e h + K.symm (K z), K z)
    rw [LinearEquiv.symm_apply_apply, hK]
  have h4 := PreservesRay.trans hP (preservesRay_shearLeft (hJ := complexI_sq) (hI := complexI_sq) (K.symm : ℂ →ₗ[ℝ] ℂ)).symm
  rw [h3] at h4
  have h6 : PreservesRay complexI_sq complexI_sq K := h4.snd_of_prod (PreservesRay.of_linear hj complexI_sq e he)
  have h7 : ∀ v, (LinearEquiv.refl ℝ ℂ) (complexI v) = complexI ((LinearEquiv.refl ℝ ℂ) v) := fun _ => rfl
  rw [preservesRay_iff_det h7] at h6
  have h8 : ((K.trans (LinearEquiv.refl ℝ ℂ).symm : ℂ ≃ₗ[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      c • (Complex.conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ) := LinearMap.ext fun z => (hK z).trans Complex.real_smul.symm
  rw [h8, LinearMap.det_smul, Complex.finrank_real_complex, Complex.det_conjAe] at h6
  nlinarith [sq_nonneg c]

/-- **The example for the orientation condition.**  In `ℂ²` with the standard structures let `W = {(z, c z̄)}`, `0 < c < 1`,
be parametrized by `A z = (z, c z̄)`, and let `H = ℂ × 0`.  The plane `W` is symplectic, `ω(A z, A i z) = (1 - c²)|z|² > 0`,
and `H` is a complex complement of `W`, but `H ⊕ ℂ → ℂ²`, `(h, z) ↦ h + A z`, reverses the orientations. -/
theorem invariantComplement_reverses {c : ℝ} (h0 : 0 < c) (h1 : c < 1) {A : ℂ →ₗ[ℝ] ℂ × ℂ}
    (hA : ∀ z, A z = (z, c * (starRingEnd ℂ) z)) {H : Submodule ℝ (ℂ × ℂ)} (hH : ∀ v, v ∈ H ↔ v.2 = 0) :
    (∀ z ≠ 0, 0 < (starRingEnd ℂ (A z).1 * (A (Complex.I * z)).1).im + (starRingEnd ℂ (A z).2 * (A (Complex.I * z)).2).im) ∧
    (∀ v ∈ H, prodJ complexI complexI v ∈ H) ∧ IsCompl (LinearMap.range A) H ∧
      ∀ (hi : ∀ v ∈ H, prodJ complexI complexI v ∈ H) (N : (↥H × ℂ) ≃ₗ[ℝ] ℂ × ℂ), (∀ h z, N (h, z) = (h : ℂ × ℂ) + A z) →
        ¬ PreservesRay (prodJ_sq (subJ_sq (prodJ_sq complexI_sq complexI_sq) H hi) complexI_sq)
          (prodJ_sq complexI_sq complexI_sq) N := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  refine ⟨fun z hz => ?_, fun v hv => ?_, ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)⟩,
    fun hi N hN => ?_⟩
  · have h2 := Complex.normSq_pos.2 hz
    rw [Complex.normSq_apply] at h2
    rw [hA, hA]
    simp
    nlinarith [mul_pos (mul_pos (sub_pos.2 h1) (by linarith : (0 : ℝ) < 1 + c)) h2]
  · rw [hH] at hv ⊢
    change Complex.I * v.2 = 0
    rw [hv, mul_zero]
  · rintro _ ⟨z, rfl⟩ hw
    rw [hH, hA] at hw
    have h3 : z = 0 := by simpa [hc0] using hw
    rw [h3, map_zero]
  · let z : ℂ := (starRingEnd ℂ) (v.2 / c)
    refine Submodule.mem_sup.2 ⟨A z, ⟨z, rfl⟩, (v.1 - z, 0), (hH _).2 rfl, ?_⟩
    rw [hA]
    refine Prod.ext (by simp) ?_
    simp only [z, Prod.snd_add, Complex.conj_conj, add_zero]
    field_simp
  · let e : ↥H ≃ₗ[ℝ] ℂ :=
      { toFun := fun h => (h : ℂ × ℂ).1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun z => ⟨(z, 0), (hH _).2 rfl⟩
        left_inv := fun h => Subtype.ext (Prod.ext rfl ((hH _).1 h.2).symm)
        right_inv := fun _ => rfl }
    refine reverses_aux h0 (hj := subJ_sq (prodJ_sq complexI_sq complexI_sq) H hi) e (fun h => rfl) (fun h z => ?_)
    rw [hN, hA]
    refine Prod.ext rfl ?_
    change (h : ℂ × ℂ).2 + _ = _
    rw [(hH _).1 h.2, zero_add]

/-- **Structures of a quotient**: if `π : V → W` is onto and complex linear for `J, j` and for `J', j'`, and `j`, `j'` define the
same orientation of `W`, then `J` and `J'` define the same orientation of `V / ker π`. -/
theorem quotRay_eq_of_surjective {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {J J' : Module.End ℝ V} (hJ : J * J = -1) (hJ' : J' * J' = -1) {j j' : Module.End ℝ W}
    (hj : j * j = -1) (hj' : j' * j' = -1) (hr : PreservesRay hj hj' (LinearEquiv.refl ℝ W)) {q : V →ₗ[ℝ] W}
    (hq : Surjective q) (h : ∀ v, q (J v) = j (q v)) (h' : ∀ v, q (J' v) = j' (q v)) {Z : Submodule ℝ V}
    (hZd : Z = LinearMap.ker q) [FiniteDimensional ℝ (V ⧸ Z)] (hZ : ∀ v ∈ Z, J v ∈ Z) (hZ' : ∀ v ∈ Z, J' v ∈ Z) :
    p1orcRay (quotJ J Z hZ) (quotJ_sq hJ Z hZ) = p1orcRay (quotJ J' Z hZ') (quotJ_sq hJ' Z hZ') := by
  subst hZd
  let e : (V ⧸ LinearMap.ker q) ≃ₗ[ℝ] W := q.quotKerEquivOfSurjective hq
  have h1 : PreservesRay (quotJ_sq hJ _ hZ) hj e := PreservesRay.of_linear _ _ _ fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H v => exact h v
  have h2 : PreservesRay (quotJ_sq hJ' _ hZ') hj' e := PreservesRay.of_linear _ _ _ fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H v => exact h' v
  have h3 := (h1.trans hr).trans h2.symm
  have h4 : (e.trans (LinearEquiv.refl ℝ W)).trans e.symm = LinearEquiv.refl ℝ _ := by
    rw [LinearEquiv.trans_refl, LinearEquiv.self_trans_symm]
  rw [h4] at h3
  have h5 : PreservesRay (quotJ_sq hJ _ hZ) (quotJ_sq hJ _ hZ) (LinearEquiv.refl ℝ _) :=
    PreservesRay.of_linear _ _ _ fun _ => rfl
  unfold PreservesRay at h3 h5
  exact h5.symm.trans h3

/-- Two structures of a product define the same orientation if those of the factors do. -/
lemma preservesRay_refl_prod {J' : Module.End ℝ V} {j' : Module.End ℝ S} {hJ : J * J = -1} {hj : j * j = -1}
    {hJ' : J' * J' = -1} {hj' : j' * j' = -1} (h : PreservesRay hJ hJ' (LinearEquiv.refl ℝ V))
    (h' : PreservesRay hj hj' (LinearEquiv.refl ℝ S)) :
    PreservesRay (prodJ_sq hJ hj) (prodJ_sq hJ' hj') (LinearEquiv.refl ℝ (V × S)) := by
  have e : (LinearEquiv.refl ℝ V).prodCongr (LinearEquiv.refl ℝ S) = LinearEquiv.refl ℝ (V × S) :=
    LinearEquiv.ext fun _ => rfl
  rw [← e]
  exact (preservesRay_prod_iff h').2 h

/-- Two structures of a finite product define the same orientation if those of the factors do. -/
lemma preservesRay_refl_pi {ι : Type*} [Fintype ι] {T : ι → Type*} [∀ i, AddCommGroup (T i)] [∀ i, Module ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)] {K K' : ∀ i, Module.End ℝ (T i)} {hK : ∀ i, K i * K i = -1}
    {hK' : ∀ i, K' i * K' i = -1} (h : ∀ i, PreservesRay (hK i) (hK' i) (LinearEquiv.refl ℝ (T i))) {d : ℕ}
    (hd : ∀ i, finrank ℝ (T i) = d) : PreservesRay (piJ_sq hK) (piJ_sq hK') (LinearEquiv.refl ℝ (∀ i, T i)) := by
  have e : LinearEquiv.piCongrRight (fun i => LinearEquiv.refl ℝ (T i)) = LinearEquiv.refl ℝ (∀ i, T i) :=
    LinearEquiv.ext fun _ => rfl
  rw [← e]
  exact PreservesRay.pi h hd

end LinearAlgebra

/-! ## 2. The constraints along `w` -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable (D : GoodData α) {J : AlmostComplexStructure E Q}

/-- **The planes `W_z = im T_z w`**, `z ∈ Σ`, for the map `w = w_p`. -/
def tangentPlane (p : D.ParSp 0) (i : Fin D.constr.ns) : Submodule ℝ E :=
  LinearMap.range ((dAt (D.mapOf p) (D.constr.pt i) : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E)

/-- **The value at `z ∈ Σ` of the section along `w`** which corresponds to `η`: `D₂exp(η₀(z)) η(z)`. -/
def evAt (p : D.ParSp 0) (i : Fin D.constr.ns) : D.centre.sections 0 →L[ℝ] E :=
  D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)) ∘L
    ⟨(LinearMap.proj (D.constr.pt i) : Section E α.dom →ₗ[ℝ] E) ∘ₗ D.centre.sec, D.centre.continuous_sec _⟩

lemma evAt_apply (p : D.ParSp 0) (i : Fin D.constr.ns) (η : D.centre.sections 0) :
    D.evAt p i η = D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)) (D.centre.sec η (D.constr.pt i)) := rfl

/-- **The constraints of the chart, carried to `w`**: the spaces `D₂exp(η₀(z)) H_{u(z)}`. -/
def movedConstr (p : D.ParSp 0) (i : Fin D.constr.ns) : Submodule ℝ E :=
  (D.constr.H i).map (D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)) : E →ₗ[ℝ] E)

variable (J) in
/-- **The constraints `H'` along `w = w_p`** (Definition 5.43, Proposition 5.45 (2)): for every `z ∈ Σ` a complement `H'_z`
of `W_z = im T_z w` in `T_{w(z)}Q` which is invariant under `J(w(z))`, and for which the isomorphism
`H'_z ⊕ T_z S → T_{w(z)}Q`, `(h, x) ↦ h + T_z w x`, preserves the orientations given by `J|H'_z`, `j(v)` and `J`. -/
structure PosConstraints (p : D.ParSp 0) where
  /-- The spaces `H'_z`. -/
  H : Fin D.constr.ns → Submodule ℝ E
  inv : ∀ i, ∀ v ∈ H i, (J.J (D.mapOf p (D.constr.pt i)) : E →ₗ[ℝ] E) v ∈ H i
  compl : ∀ i, IsCompl (D.tangentPlane p i) (H i)
  pos : ∀ i, ∃ N : (↥(H i) × E2) ≃ₗ[ℝ] E,
    (∀ h x, N (h, x) = (h : E) + (dAt (D.mapOf p) (D.constr.pt i) : E2 →L[ℝ] E) x) ∧
    PreservesRay (prodJ_sq (subJ_sq (almostComplex_sq J (D.mapOf p (D.constr.pt i))) (H i) (inv i))
      (almostComplex_sq (D.strAt p) (D.constr.pt i))) (almostComplex_sq J (D.mapOf p (D.constr.pt i))) N

/-- **A `(Ξ, ∅)`-subspace** (Definition 5.48): a space `N` of sections along `w` of class `(3, δ₀)`, read as sections along
`u`, with values in `W_z` at the points `z ∈ Σ`, such that the evaluation `N → ⊕_z W_z` is an isomorphism. -/
structure XiSubspace (p : D.ParSp 0) where
  /-- The space `N`. -/
  N : Submodule ℝ (D.centre.sections 0)
  mem : ∀ n ∈ N, ∀ i, D.evAt p i n ∈ D.tangentPlane p i
  inj : ∀ n ∈ N, (∀ i, D.evAt p i n = 0) → n = 0
  surj : ∀ w : ∀ i, ↥(D.tangentPlane p i), ∃ n ∈ N, ∀ i, D.evAt p i n = w i

namespace XiSubspace

variable {D} {p : D.ParSp 0} (N : D.XiSubspace p)

/-- The inverse of the evaluation `N → ⊕_z W_z`. -/
def lift : (∀ i, ↥(D.tangentPlane p i)) →L[ℝ] D.centre.sections 0 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (N.surj w).choose
      map_add' := fun w w' => by
        obtain ⟨h1, h2⟩ := (N.surj w).choose_spec
        obtain ⟨h1', h2'⟩ := (N.surj w').choose_spec
        obtain ⟨h3, h4⟩ := (N.surj (w + w')).choose_spec
        refine sub_eq_zero.1 (N.inj _ (N.N.sub_mem h3 (N.N.add_mem h1 h1')) fun i => ?_)
        rw [map_sub, map_add, h2, h2', h4]; exact sub_self _
      map_smul' := fun r w => by
        obtain ⟨h1, h2⟩ := (N.surj w).choose_spec
        obtain ⟨h3, h4⟩ := (N.surj (r • w)).choose_spec
        refine sub_eq_zero.1 (N.inj _ (N.N.sub_mem h3 (N.N.smul_mem r h1)) fun i => ?_)
        rw [map_sub, map_smul, h2, h4]; exact sub_self _ }

lemma lift_mem (w : ∀ i, ↥(D.tangentPlane p i)) : N.lift w ∈ N.N := (N.surj w).choose_spec.1

lemma evAt_lift (w : ∀ i, ↥(D.tangentPlane p i)) (i : Fin D.constr.ns) : D.evAt p i (N.lift w) = w i :=
  (N.surj w).choose_spec.2 i

variable {K K' : Fin D.constr.ns → Submodule ℝ E} (hK : ∀ i, IsCompl (D.tangentPlane p i) (K i))
  (hK' : ∀ i, IsCompl (D.tangentPlane p i) (K' i))

/-- **The projection of `H³` onto `H³_K = {η | η(z) ∈ K_z, z ∈ Σ}` along `N`** (Remark 5.49: `H³ = N ⊕ H³_K`), for complements
`K_z` of `W_z`. -/
def proj : D.centre.sections 0 →L[ℝ] D.centre.sections 0 :=
  ContinuousLinearMap.id ℝ _ - N.lift ∘L ContinuousLinearMap.pi fun i =>
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto _ _ (hK i)) ∘L D.evAt p i

lemma sub_proj_mem (η : D.centre.sections 0) : η - N.proj hK η ∈ N.N := by
  have h : η - N.proj hK η = N.lift fun i => Submodule.projectionOnto _ _ (hK i) (D.evAt p i η) := sub_sub_cancel _ _
  rw [h]; exact N.lift_mem _

lemma evAt_proj_mem (η : D.centre.sections 0) (i : Fin D.constr.ns) : D.evAt p i (N.proj hK η) ∈ K i := by
  have h : D.evAt p i (N.proj hK η) = D.evAt p i η - (Submodule.projectionOnto _ _ (hK i) (D.evAt p i η) : E) := by
    change D.evAt p i (η - N.lift _) = _
    rw [map_sub, N.evAt_lift]; rfl
  have h1 := Submodule.projectionOnto_apply_eq_zero_iff (hK i) (x := D.evAt p i η - (Submodule.projectionOnto _ _ (hK i) (D.evAt p i η) : E))
  rw [h, ← h1, map_sub, Submodule.projectionOnto_apply_left, sub_self]

/-- The projection is determined by the decomposition `H³ = N ⊕ H³_K`. -/
lemma proj_eq {η ζ : D.centre.sections 0} (h1 : η - ζ ∈ N.N) (h2 : ∀ i, D.evAt p i ζ ∈ K i) : N.proj hK η = ζ := by
  have h3 : N.proj hK η - ζ ∈ N.N := by
    have : N.proj hK η - ζ = (η - ζ) - (η - N.proj hK η) := by abel
    rw [this]; exact N.N.sub_mem h1 (N.sub_proj_mem hK η)
  refine sub_eq_zero.1 (N.inj _ h3 fun i => ?_)
  refine Submodule.disjoint_def.1 (hK i).disjoint _ (N.mem _ h3 i) ?_
  rw [map_sub]; exact (K i).sub_mem (N.evAt_proj_mem hK η i) (h2 i)

lemma proj_proj (η : D.centre.sections 0) : N.proj hK (N.proj hK' η) = N.proj hK η := by
  refine N.proj_eq hK ?_ (N.evAt_proj_mem hK η)
  have : N.proj hK' η - N.proj hK η = (η - N.proj hK η) - (η - N.proj hK' η) := by abel
  rw [this]; exact N.N.sub_mem (N.sub_proj_mem hK η) (N.sub_proj_mem hK' η)

lemma proj_of_mem {η : D.centre.sections 0} (h : ∀ i, D.evAt p i η ∈ K i) : N.proj hK η = η :=
  N.proj_eq hK (by rw [sub_self]; exact N.N.zero_mem) h

end XiSubspace

/-! ## 3. The structure `J` of the space `ℂ^nodes ⊕ E ⊕ H³_{H'}`, carried to the tangent space -/

variable (hJ : IsTame om J) {p : D.ParSp 0} (hp : p ∈ D.orientedSet hJ)

include hJ hp in
/-- `D₂exp(η₀(z))` is injective on `H_{u(z)}`, and the image is a complement of `W_z`. -/
lemma moved_facts (i : Fin D.constr.ns) :
    (∀ h : ↥(D.constr.H i), D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)) (h : E) = 0 → h = 0) ∧
      IsCompl (D.tangentPlane p i) (D.movedConstr p i) := by
  obtain ⟨N, hN, -⟩ := D.exists_constrIso hJ hp i
  refine ⟨fun h hh => ?_, Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)⟩
  · have h1 : N (h, 0) = 0 := by rw [hN, hh, map_zero, add_zero]
    exact congrArg Prod.fst (N.map_eq_zero_iff.1 h1)
  · rintro _ ⟨x, rfl⟩ ⟨h, hh, hx⟩
    have h1 : N (⟨h, hh⟩, -x) = 0 := by
      rw [hN, map_neg]
      exact add_neg_eq_zero.2 hx
    have h2 : -x = 0 := congrArg Prod.snd (N.map_eq_zero_iff.1 h1)
    rw [neg_eq_zero.1 h2, map_zero]
  · obtain ⟨⟨h, x⟩, rfl⟩ := N.surjective v
    rw [hN, add_comm]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨h, h.2, rfl⟩

include hJ hp in
lemma isCompl_movedConstr (i : Fin D.constr.ns) : IsCompl (D.tangentPlane p i) (D.movedConstr p i) :=
  (D.moved_facts hJ hp i).2

include hp hJ in
/-- `E_u` is the space of the sections with values in the constraints `D₂exp(η₀(z)) H_{u(z)}`. -/
lemma exists_incE_of_moved (hd : ∀ i, IsUnit (D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i))))
    {η : D.centre.sections 0} (h : ∀ i, D.evAt p i η ∈ D.movedConstr p i) : ∃ w, D.incE w = η := by
  refine D.exists_sec_eq fun z hz => ?_
  obtain ⟨i, rfl⟩ := D.exists_constr_pt hz
  obtain ⟨v, hv, h1⟩ := h i
  have h2 : ∀ v, Ring.inverse (D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)))
      (D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)) v) = v := fun v =>
    congrArg (fun S : E →L[ℝ] E => S v) (Ring.inverse_mul_cancel _ (hd i))
  have h3 : v = D.centre.sec η (D.constr.pt i) := by
    rw [← h2 v, ← h2 (D.centre.sec η (D.constr.pt i))]; exact congrArg _ h1
  exact h3 ▸ hv

lemma evAt_incE_mem (p : D.ParSp 0) (w : D.Eu 0) (i : Fin D.constr.ns) : D.evAt p i (D.incE w) ∈ D.movedConstr p i :=
  ⟨_, D.sec_mem_tangent w (D.constr_pt_mem i), rfl⟩

namespace PosConstraints

variable {D} (C : D.PosConstraints J p) (N : D.XiSubspace p)

/-- **The complex structure on `E_u`**: `H³_{H'}` is invariant under `ζ ↦ J(w) ζ`, and the projections along `N` identify it with
the space `E_u` of the chart. -/
def etaJ : D.Eu 0 →L[ℝ] D.Eu 0 :=
  D.exists_leftInverse_incE.choose ∘L N.proj (D.isCompl_movedConstr hJ hp) ∘L D.gaugeOp J p ∘L N.proj C.compl ∘L D.incE

end PosConstraints

variable {D} in
/-- **The structure `J_{H'}` of the tangent space at `p`** (Proposition 5.54): the multiplication by `i` on the gluing
parameters and on the deformations, and the structure `etaJ` on `E_u ≅ H³_{H'}`. -/
def PosConstraints.tangentJ (C : D.PosConstraints J p) (N : D.XiSubspace p) : D.ParSp 0 →L[ℝ] D.ParSp 0 :=
  (LinearMap.toContinuousLinearMap ((LinearMap.lsmul ℂ (α.dom.nodes → ℂ) Complex.I).restrictScalars ℝ)).prodMap
    ((haveI : FiniteDimensional ℝ D.family.𝔡.E := FiniteDimensional.complexToReal _
      LinearMap.toContinuousLinearMap D.defJ).prodMap (C.etaJ hJ hp N))

variable {D} in
lemma PosConstraints.tangentJ_apply (C : D.PosConstraints J p) (N : D.XiSubspace p) (x : D.ParSp 0) : C.tangentJ hJ hp N x = (Complex.I • x.1, (D.defJ x.2.1, C.etaJ hJ hp N x.2.2)) := rfl

/-! ## 4. Properties of the structure -/

section Properties

variable [IsEmpty α.dom.nodes] (hU : D.IsShort J) (hR : D.IsWithinExpRadius)

include hU hR in
/-- The operator `gaugeOp` is `ζ ↦ J(w) ζ` for the sections along `w`. -/
lemma evAt_gaugeOp (hp : p ∈ D.fillDom) (i : Fin D.constr.ns) (η : D.centre.sections 0) :
    D.evAt p i (D.gaugeOp J p η) = J.J (D.mapOf p (D.constr.pt i)) (D.evAt p i η) := by
  have h := D.units_secOf hU hR hp (D.constr.pt i) ⟨zero_le_one, le_rfl⟩
  simp only [one_smul] at h
  exact (congrArg (D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)))
    (D.isGaugeOp_gaugeOp hU hR hp η (D.constr.pt i))).trans (dex_gaugeJ h.1.2 h.2 _)

include hU hR in
lemma isUnit_dex_constr (hp : p ∈ D.fillDom) (i : Fin D.constr.ns) :
    IsUnit (D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i))) := by
  have h := D.units_secOf hU hR hp (D.constr.pt i) ⟨zero_le_one, le_rfl⟩
  simp only [one_smul] at h
  exact h.2

namespace PosConstraints

variable {D} (C : D.PosConstraints J p) (N : D.XiSubspace p)

include hU hR

/-- In `H³` the structure `etaJ` is `η ↦ P (J(w) P' η)`, with the projections `P'` onto `H³_{H'}` and `P` onto `E_u` along `N`. -/
lemma incE_etaJ (η : D.Eu 0) : D.incE (C.etaJ hJ hp N η) =
    N.proj (D.isCompl_movedConstr hJ hp) (D.gaugeOp J p (N.proj C.compl (D.incE η))) := by
  obtain ⟨w, hw⟩ := D.exists_incE_of_moved hJ hp (D.isUnit_dex_constr hU hR (D.orientedSet_subset hJ hp))
    (N.evAt_proj_mem (D.isCompl_movedConstr hJ hp) (D.gaugeOp J p (N.proj C.compl (D.incE η))))
  change D.incE (D.exists_leftInverse_incE.choose (N.proj (D.isCompl_movedConstr hJ hp)
    (D.gaugeOp J p (N.proj C.compl (D.incE η))))) = _
  rw [← hw, D.exists_leftInverse_incE.choose_spec w]

lemma evAt_gaugeOp_mem (hd : p ∈ D.fillDom) {ζ : D.centre.sections 0} (h : ∀ i, D.evAt p i ζ ∈ C.H i) (i : Fin D.constr.ns) :
    D.evAt p i (D.gaugeOp J p ζ) ∈ C.H i := by
  rw [D.evAt_gaugeOp hU hR hd]
  exact C.inv i _ (h i)

/-- **The description of `etaJ`.**  Write `η = n + ζ` with `n ∈ N` and `ζ ∈ H³_{H'}`.  Then `etaJ η = n' + J(w) ζ` with `n' ∈ N`:
under the identification `E_u ≅ H³ / N ≅ H³_{H'}` the structure is `ζ ↦ J(w) ζ`. -/
theorem etaJ_spec {η η' : D.Eu 0} {ζ : D.centre.sections 0} (h1 : D.incE η - ζ ∈ N.N) (h2 : ∀ i, D.evAt p i ζ ∈ C.H i) :
    C.etaJ hJ hp N η = η' ↔ D.incE η' - D.gaugeOp J p ζ ∈ N.N := by
  have e := C.incE_etaJ hJ hp hU hR N η
  rw [N.proj_eq C.compl h1 h2] at e
  constructor
  · rintro rfl
    rw [e, ← neg_sub]
    exact N.N.neg_mem (N.sub_proj_mem _ _)
  · intro h
    refine D.incE_injective (e.trans (N.proj_eq _ ?_ fun i => D.evAt_incE_mem p η' i))
    rw [← neg_sub]; exact N.N.neg_mem h

lemma etaJ_sq (η : D.Eu 0) : C.etaJ hJ hp N (C.etaJ hJ hp N η) = -η := by
  refine D.incE_injective ?_
  have hG := C.evAt_gaugeOp_mem hU hR (D.orientedSet_subset hJ hp) (N.evAt_proj_mem C.compl (D.incE η))
  rw [C.incE_etaJ hJ hp hU hR, C.incE_etaJ hJ hp hU hR, N.proj_proj, N.proj_of_mem C.compl hG,
    D.gaugeOp_sq hU hR (D.orientedSet_subset hJ hp), map_neg, N.proj_proj, N.proj_of_mem _ fun i => D.evAt_incE_mem p η i,
    map_neg]

/-- `J_{H'}² = -1`. -/
theorem tangentJ_sq (x : D.ParSp 0) : C.tangentJ hJ hp N (C.tangentJ hJ hp N x) = -x := by
  rw [tangentJ_apply, tangentJ_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (C.etaJ_sq hJ hp hU hR N _))
  · exact (smul_smul _ _ _).trans (by rw [Complex.I_mul_I, neg_one_smul]; rfl)
  · exact p1orc_J_J D.defJ_sq _

/-- **On the sections which vanish on `Σ` the structures `J_{H'}` and `J_p` agree.** -/
theorem tangentJ_eq_of_ker {x : D.ParSp 0} (hx : D.finitePart x = 0) :
    C.tangentJ hJ hp N x = D.tangentJ hJ p x := by
  have hd := D.orientedSet_subset hJ hp
  obtain ⟨h1, h2⟩ := D.finitePart_eq_zero.1 hx
  obtain ⟨w', h3, h4, h5⟩ := D.kerOp_eq hU hR hd hx
  have h0 : ∀ i, D.evAt p i (D.incE x.2.2) = 0 := fun i => by
    rw [evAt_apply]
    exact (congrArg _ (h2 _ (D.constr_pt_mem i))).trans (map_zero _)
  have e : C.etaJ hJ hp N x.2.2 = w' := by
    refine (C.etaJ_spec hJ hp hU hR N (ζ := D.incE x.2.2) (by rw [sub_self]; exact N.N.zero_mem)
      fun i => by rw [h0]; exact Submodule.zero_mem _).2 ?_
    rw [h4, sub_self]; exact N.N.zero_mem
  rw [GoodData.tangentJ, D.tangentField_of_ker _ _ hx, h3, tangentJ_apply, e]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact Subsingleton.elim (α := α.dom.nodes → ℂ) _ _
  · change D.defJ x.2.1 = 0
    rw [h1]; exact map_zero _

omit hU hR [IsEmpty α.dom.nodes] in
include hJ hp in
/-- The projection of `D₂exp(η₀(z)) H_{u(z)}` onto `H'_z` along `W_z`. -/
lemma exists_constrEquiv (i : Fin D.constr.ns) : ∃ g : ↥(D.constr.H i) ≃ₗ[ℝ] ↥(C.H i),
    ∀ h : ↥(D.constr.H i), D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)) (h : E) - (g h : E) ∈ D.tangentPlane p i := by
  obtain ⟨hinj, hc⟩ := D.moved_facts hJ hp i
  let a : ↥(D.constr.H i) →ₗ[ℝ] E :=
    (D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)) : E →ₗ[ℝ] E) ∘ₗ (D.constr.H i).subtype
  have ha : Injective a := (injective_iff_map_eq_zero _).2 hinj
  have hr : LinearMap.range a = D.movedConstr p i := by
    rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
  have hc' : IsCompl (D.tangentPlane p i) (LinearMap.range a) := hr ▸ hc
  let g : ↥(D.constr.H i) ≃ₗ[ℝ] ↥(C.H i) := (LinearEquiv.ofInjective a ha).trans
    ((Submodule.quotientEquivOfIsCompl _ _ hc').symm.trans (Submodule.quotientEquivOfIsCompl _ _ (C.compl i)))
  refine ⟨g, fun h => (Submodule.Quotient.eq (D.tangentPlane p i)).1 ?_⟩
  let y := (Submodule.quotientEquivOfIsCompl _ _ hc').symm (LinearEquiv.ofInjective a ha h)
  have h1 : (Submodule.Quotient.mk (g h : E) : E ⧸ D.tangentPlane p i) = y :=
    Submodule.mk_quotientEquivOfIsCompl_apply (C.compl i) y
  have h2 := Submodule.mk_quotientEquivOfIsCompl_apply hc' y
  rw [LinearEquiv.apply_symm_apply] at h2
  exact h2.trans h1.symm

omit hU hR [IsEmpty α.dom.nodes] in
include hp in
/-- **The projection along `W_z` preserves the orientations** of the constraint of the chart and of `H'_z`. -/
theorem preservesRay_constrEquiv (i : Fin D.constr.ns) {g : ↥(D.constr.H i) ≃ₗ[ℝ] ↥(C.H i)}
    (hg : ∀ h : ↥(D.constr.H i), D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)) (h : E) - (g h : E) ∈ D.tangentPlane p i) :
    PreservesRay (D.constrJ_sq hJ i) (subJ_sq (almostComplex_sq J (D.mapOf p (D.constr.pt i))) (C.H i) (C.inv i)) g := by
  obtain ⟨N₁, h1, h2⟩ := D.exists_constrIso hJ hp i
  obtain ⟨N₂, h3, h4⟩ := C.pos i
  refine PreservesRay.of_slices (hN := almostComplex_sq (D.strAt p) (D.constr.pt i))
    (hN' := almostComplex_sq (D.strAt p) (D.constr.pt i)) h2 h4
    (g := LinearEquiv.refl ℝ E2) (PreservesRay.of_linear _ _ _ fun _ => rfl) (fun x => ?_) fun h => ?_
  · rw [h1, h3]; change _ = ((0 : ↥(C.H i)) : E) + _
    rw [Submodule.coe_zero, Submodule.coe_zero, map_zero]; rfl
  · obtain ⟨x, hx⟩ := hg h
    refine ⟨x, ?_⟩
    rw [h1, h3, map_zero, add_zero]
    exact (add_eq_of_eq_sub' hx).symm

/-- The structure of the constraint `H_{u(z)}` of the chart which corresponds to `J(w(z))|H'_z` under the projection along `W_z`. -/
def chartJ (i : Fin D.constr.ns) : Module.End ℝ ↥(D.constr.H i) :=
  ((C.exists_constrEquiv hJ hp i).choose.symm : ↥(C.H i) →ₗ[ℝ] ↥(D.constr.H i)) ∘ₗ
    subJ (J.J (D.mapOf p (D.constr.pt i)) : E →ₗ[ℝ] E) (C.H i) (C.inv i) ∘ₗ
      ((C.exists_constrEquiv hJ hp i).choose : ↥(D.constr.H i) →ₗ[ℝ] ↥(C.H i))

omit hU hR [IsEmpty α.dom.nodes] in
lemma constrEquiv_chartJ (i : Fin D.constr.ns) (h : ↥(D.constr.H i)) :
    (C.exists_constrEquiv hJ hp i).choose (C.chartJ hJ hp i h) =
      subJ (J.J (D.mapOf p (D.constr.pt i)) : E →ₗ[ℝ] E) (C.H i) (C.inv i) ((C.exists_constrEquiv hJ hp i).choose h) :=
  LinearEquiv.apply_symm_apply _ _

omit hU hR [IsEmpty α.dom.nodes] in
lemma chartJ_sq (i : Fin D.constr.ns) : C.chartJ hJ hp i * C.chartJ hJ hp i = -1 := LinearMap.ext fun h => by
  refine (C.exists_constrEquiv hJ hp i).choose.injective ?_
  rw [Module.End.mul_apply, constrEquiv_chartJ, constrEquiv_chartJ,
    p1orc_J_J (subJ_sq (almostComplex_sq J (D.mapOf p (D.constr.pt i))) (C.H i) (C.inv i))]
  exact (map_neg _ _).symm

omit hU hR [IsEmpty α.dom.nodes] in
/-- The structures `chartJ` and `constrJ` of `H_{u(z)}` define the same orientation. -/
theorem preservesRay_chartJ (i : Fin D.constr.ns) :
    PreservesRay (C.chartJ_sq hJ hp i) (D.constrJ_sq hJ i) (LinearEquiv.refl ℝ _) := by
  set g := (C.exists_constrEquiv hJ hp i).choose with hg
  have h1 := C.preservesRay_constrEquiv hJ hp i (C.exists_constrEquiv hJ hp i).choose_spec
  have h2 : PreservesRay (C.chartJ_sq hJ hp i) (subJ_sq (almostComplex_sq J (D.mapOf p (D.constr.pt i))) (C.H i) (C.inv i)) g :=
    PreservesRay.of_linear _ _ _ (C.constrEquiv_chartJ hJ hp i)
  have h3 := h2.trans h1.symm
  rwa [LinearEquiv.self_trans_symm] at h3

/-- **The finite-dimensional part** `(a, v, (η(z))_z)` is complex linear for `J_{H'}` and the structures `chartJ`. -/
theorem finitePart_tangentJ (x : D.ParSp 0) :
    D.finitePart (C.tangentJ hJ hp N x) = D.partJ (C.chartJ hJ hp) (D.finitePart x) := by
  have hd := D.orientedSet_subset hJ hp
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  set g := (C.exists_constrEquiv hJ hp i).choose with hg
  have hgs := (C.exists_constrEquiv hJ hp i).choose_spec
  rw [← hg] at hgs
  let W := D.tangentPlane p i
  let L := D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i))
  let h : ↥(D.constr.H i) := (D.finitePart x).2.2 i
  let h' : ↥(D.constr.H i) := (D.finitePart (C.tangentJ hJ hp N x)).2.2 i
  change h' = C.chartJ hJ hp i h
  let ζ := N.proj C.compl (D.incE x.2.2)
  have a1 : D.evAt p i ζ = g h := by
    have b1 : D.evAt p i (D.incE x.2.2 - ζ) ∈ W := N.mem _ (N.sub_proj_mem C.compl _) i
    have b2 : D.evAt p i ζ - g h ∈ W := by
      have : D.evAt p i ζ - g h = (L h - g h) - D.evAt p i (D.incE x.2.2 - ζ) := by
        rw [map_sub]; change _ = (L h - g h) - (L h - _); abel
      rw [this]; exact W.sub_mem (hgs h) b1
    exact sub_eq_zero.1 (Submodule.disjoint_def.1 (C.compl i).disjoint _ b2
      ((C.H i).sub_mem (N.evAt_proj_mem C.compl _ i) (g h).2))
  have a2 : D.evAt p i (D.gaugeOp J p ζ) = g (C.chartJ hJ hp i h) := by
    rw [D.evAt_gaugeOp hU hR hd, a1, C.constrEquiv_chartJ hJ hp i h]; rfl
  have a3 : L h' - g (C.chartJ hJ hp i h) ∈ W := by
    have b1 : D.evAt p i (D.gaugeOp J p ζ - D.incE (C.etaJ hJ hp N x.2.2)) ∈ W := by
      rw [C.incE_etaJ hJ hp hU hR]
      exact N.mem _ (N.sub_proj_mem _ _) i
    rw [map_sub, a2] at b1
    rw [← neg_sub]; exact W.neg_mem b1
  have a4 : L ((h' - C.chartJ hJ hp i h : ↥(D.constr.H i)) : E) = 0 := by
    refine Submodule.disjoint_def.1 (D.isCompl_movedConstr hJ hp i).disjoint _ ?_ ⟨_, (h' - C.chartJ hJ hp i h).2, rfl⟩
    have : L ((h' - C.chartJ hJ hp i h : ↥(D.constr.H i)) : E) =
        (L h' - g (C.chartJ hJ hp i h)) - (L (C.chartJ hJ hp i h : ↥(D.constr.H i)) - g (C.chartJ hJ hp i h)) := by
      rw [Submodule.coe_sub, map_sub]; abel
    rw [this]; exact W.sub_mem a3 (hgs _)
  exact sub_eq_zero.1 ((D.moved_facts hJ hp i).1 _ a4)

omit hU hR in
/-- **The two structures of the finite-dimensional part define the same orientation.** -/
theorem preservesRay_partJ :
    haveI : FiniteDimensional ℝ D.family.𝔡.E := FiniteDimensional.complexToReal _
    PreservesRay (D.partJ_sq (C.chartJ_sq hJ hp)) (D.partJ_sq (D.constrJ_sq hJ)) (LinearEquiv.refl ℝ _) := by
  have : FiniteDimensional ℝ D.family.𝔡.E := FiniteDimensional.complexToReal _
  have hdim : ∀ i, finrank ℝ ↥(D.constr.H i) = finrank ℝ E - 2 := fun i => by
    obtain ⟨N₁, -, -⟩ := D.exists_constrIso hJ hp i
    have h := N₁.finrank_eq
    rw [Module.finrank_prod] at h
    have h2 : finrank ℝ E2 = 2 := by simp
    omega
  have h1 := preservesRay_refl_pi (C.preservesRay_chartJ hJ hp) hdim
  have h2 : PreservesRay D.defJ_sq D.defJ_sq (LinearEquiv.refl ℝ D.family.𝔡.E) := PreservesRay.of_linear _ _ _ fun _ => rfl
  have h3 := preservesRay_refl_prod h2 h1
  have hI : ((LinearMap.lsmul ℂ (α.dom.nodes → ℂ) Complex.I).restrictScalars ℝ : Module.End ℝ (α.dom.nodes → ℂ)) *
      (LinearMap.lsmul ℂ (α.dom.nodes → ℂ) Complex.I).restrictScalars ℝ = -1 := LinearMap.ext fun v => by
    change Complex.I • Complex.I • v = -v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have h4 : PreservesRay hI hI (LinearEquiv.refl ℝ (α.dom.nodes → ℂ)) := PreservesRay.of_linear _ _ _ fun _ => rfl
  exact preservesRay_refl_prod h4 h3

end PosConstraints

end Properties

/-! ## 5. Constraints and subspaces `N` exist -/

variable (J) in
/-- The constraints `H'` can be chosen at each point of `Σ` separately. -/
theorem nonempty_posConstraints_iff {p : D.ParSp 0} : Nonempty (D.PosConstraints J p) ↔ ∀ i,
    ∃ (H : Submodule ℝ E) (hH : ∀ v ∈ H, (J.J (D.mapOf p (D.constr.pt i)) : E →ₗ[ℝ] E) v ∈ H),
      IsCompl (LinearMap.range ((dAt (D.mapOf p) (D.constr.pt i) : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E)) H ∧
      ∃ N : (↥H × E2) ≃ₗ[ℝ] E, (∀ h x, N (h, x) = (h : E) + ((dAt (D.mapOf p) (D.constr.pt i) : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E) x) ∧
        PreservesRay (prodJ_sq (subJ_sq (almostComplex_sq J (D.mapOf p (D.constr.pt i))) H hH)
          (almostComplex_sq (D.strAt p) (D.constr.pt i))) (almostComplex_sq J (D.mapOf p (D.constr.pt i))) N := by
  constructor
  · rintro ⟨C⟩ i
    exact ⟨C.H i, C.inv i, C.compl i, C.pos i⟩
  · intro h
    choose H hH h1 h2 using h
    exact ⟨⟨H, hH, h1, h2⟩⟩

include hJ in
/-- **Constraints exist if `Σ` is a stab-set for `w`** in the sense of Definition 5.43, that is, if the planes `W_z = im T_z w` are
symplectic and `T_z w` preserves the orientations given by `j(v)` and `ω`. -/
theorem nonempty_posConstraints_of_symplectic {p : D.ParSp 0}
    (h : ∀ i, ∃ x : E2, 0 < om.form (D.mapOf p (D.constr.pt i)) ((dAt (D.mapOf p) (D.constr.pt i) : E2 →L[ℝ] E) x)
      ((dAt (D.mapOf p) (D.constr.pt i) : E2 →L[ℝ] E) ((D.strAt p).J (D.constr.pt i) x))) :
    Nonempty (D.PosConstraints J p) := (D.nonempty_posConstraints_iff J).2 fun i => by
  obtain ⟨x, hx⟩ := h i
  exact exists_posComplement_of_form (almostComplex_sq J (D.mapOf p (D.constr.pt i)))
    (almostComplex_sq (D.strAt p) (D.constr.pt i)) (by simp) _
    ((ContinuousLinearMap.coeLM ℝ).comp (om.form (D.mapOf p (D.constr.pt i)) : E →ₗ[ℝ] E →L[ℝ] ℝ)) (om.antisymm _)
    (hJ _) (x := x) hx

include hJ in
/-- **At the centre of the chart constraints exist**: `Σ` is a stab-set for the map `u`. -/
theorem nonempty_posConstraints_zero : Nonempty (D.PosConstraints J 0) := by
  have h1 : D.mapOf 0 = α.u := by
    unfold mapOf
    rw [D.secOf_zero]; exact expMap_zero
  refine D.nonempty_posConstraints_of_symplectic hJ fun i => ?_
  obtain ⟨-, hpos⟩ := D.stab.symplectic _ (D.constr_pt_mem i)
  obtain ⟨x, hx⟩ := exists_ne (0 : E2)
  refine ⟨x, ?_⟩
  rw [h1, D.strAt_J_constr D.zero_mem_fillDom i]
  exact hpos x hx

/-- **There are `(Ξ, ∅)`-subspaces.** -/
theorem nonempty_xiSubspace {p : D.ParSp 0}
    (hd : ∀ i, IsUnit (D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)))) : Nonempty (D.XiSubspace p) := by
  have hns : ∀ i, D.constr.pt i ∉ nodalPts α.dom := fun i hi =>
    D.stab.toIsPartialStabilization.notMem_special (D.constr_pt_mem i) (Or.inr hi)
  have hinj : Injective D.constr.pt := fun i j hij =>
    D.stabFinset.equivFin.symm.injective (Subtype.ext hij)
  have key : ∀ i (c : E), ∃ w : D.centre.sections 0, D.evAt p i w = c ∧ ∀ j, j ≠ i → D.evAt p j w = 0 := fun i c => by
    have hN : (⋃ j ∈ ({i}ᶜ : Set (Fin D.constr.ns)), {D.constr.pt j})ᶜ ∈ 𝓝 (D.constr.pt i) := by
      refine ((toFinite _).isClosed_biUnion fun j _ => isClosed_singleton).isOpen_compl.mem_nhds ?_
      simp only [mem_compl_iff, mem_iUnion, not_exists, mem_singleton_iff]
      exact fun j hj h => hj (hinj h.symm)
    obtain ⟨w, -, h2, h3⟩ := D.centre.exists_smooth_section_value (hns i) hN
      (Ring.inverse (D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i))) c)
    refine ⟨w, ?_, fun j hj => ?_⟩
    · exact (congrArg _ h2).trans (congrArg (fun S : E →L[ℝ] E => S c) (Ring.mul_inverse_cancel _ (hd i)))
    · exact (congrArg _ (h3 _ fun h => h (mem_biUnion hj rfl))).trans
        (map_zero (D.L.dex (α.u (D.constr.pt j)) (D.secOf p (D.constr.pt j))))
  let Ev : D.centre.sections 0 →ₗ[ℝ] (Fin D.constr.ns → E) := LinearMap.pi fun i => (D.evAt p i : _ →ₗ[ℝ] E)
  have hEv : ∀ η i, Ev η i = D.evAt p i η := fun _ _ => rfl
  have hs : LinearMap.range Ev = ⊤ := LinearMap.range_eq_top.2 fun c => by
    choose w h1 h2 using fun i => key i (c i)
    refine ⟨∑ i, w i, funext fun j => ?_⟩
    rw [hEv, map_sum, Finset.sum_eq_single j (fun i _ hij => h2 i j hij.symm) fun h => (h (Finset.mem_univ j)).elim, h1]
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective Ev hs
  have hR' : ∀ c i, D.evAt p i (R c) = c i := fun c i => congrFun (congrArg (fun T => T c) hR) i
  let ι : (∀ i, ↥(D.tangentPlane p i)) →ₗ[ℝ] (Fin D.constr.ns → E) :=
    LinearMap.pi fun i => (D.tangentPlane p i).subtype ∘ₗ LinearMap.proj i
  refine ⟨⟨LinearMap.range (R ∘ₗ ι), ?_, ?_, fun w => ⟨_, ⟨w, rfl⟩, fun i => hR' _ i⟩⟩⟩
  · rintro _ ⟨w, rfl⟩ i
    rw [LinearMap.comp_apply, hR']; exact (w i).2
  · rintro _ ⟨w, rfl⟩ h
    have : w = 0 := funext fun i => Subtype.ext ((hR' _ i).symm.trans (h i))
    rw [this, map_zero]

end GoodData

end GWMemoir.General
