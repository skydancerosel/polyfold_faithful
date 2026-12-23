import GWMemoir.G1WB3
import Polyfold.Examples.OrbifoldSquareAlgebra

/-!
# The weight function with values in `ℂ²`, and real coordinates

The fibre is `ℂ² ∋ (v₁, v₂)`; the branches are `(σ_l(z), 0)`, and they are compared with the
section `f(z, w) = (0, w)`.

## Main definitions

* `g1wLam2 x y v`: `g1wLam x y v₁` if `v₂ = 0`, and `0` otherwise.
* `g1wbReal f`: a map `f : ℂ → ℂ` read on `ℝ² = Fin 2 → ℝ` through `cE`.

## Main results

* `g1wLam2_smul`, `finsum_g1wLam2`, `G1wbRep.rep2`, `g1wLam2_section_pos_iff`.
* `G1wbRep.contDiff_real`, `G1wbRep.fderiv_real_zero`: smoothness of `σ_l` on `ℝ²`, and its
  derivative at a zero: bijective, with negative determinant.
* `G1wbRep.contDiff_branch`, `G1wbRep.fderiv_sub_branch`: in any linear coordinates
  `e : F ≃ ℂ²`, the branch `p ↦ (σ_l(z), 0)` is smooth, and the derivative of `f - (σ_l, 0)` at a
  zero is bijective with negative determinant.
-/

open Set Function Topology Filter ComplexConjugate

open scoped ContDiff

open Polyfold.Examples.OrbifoldSquare (cE)

noncomputable section

namespace GWMemoir

/-! ### Values in `ℂ²` -/

/-- **The weight function with values in `ℂ²`**: the average of the indicators of
`v = (s(x, y, u, t), 0)`. -/
def g1wLam2 (x y : ℂ) (v : ℂ × ℂ) : ℚ≥0 := if v.2 = 0 then g1wLam x y v.1 else 0

/-- **Invariance**, `λ` acting on `ℂ²` by `conj λ`. -/
theorem g1wLam2_smul {l : ℂ} (hl : l ≠ 0) (x y : ℂ) (v : ℂ × ℂ) :
    g1wLam2 (l ^ 4 * x) (l ^ 6 * y) (conj l * v.1, conj l * v.2) = g1wLam2 x y v := by
  unfold g1wLam2
  refine if_congr ?_ (g1wLam_smul hl x y v.1) rfl
  change conj l * v.2 = 0 ↔ _
  rw [mul_eq_zero, or_iff_right ((map_ne_zero _).2 hl)]

theorem g1wLam2_pos_iff (x y : ℂ) (v : ℂ × ℂ) :
    0 < g1wLam2 x y v ↔ v.2 = 0 ∧ 0 < g1wLam x y v.1 := by
  unfold g1wLam2
  split_ifs with h
  · exact (and_iff_right h).symm
  · exact ⟨fun h1 => absurd h1 (lt_irrefl _), fun h1 => absurd h1.1 h⟩

/-- The values of positive weight satisfy `v₂ = 0`, `ρ |v₁| ≤ 1`. -/
theorem g1wbRho_mul_norm_le_of_g1wLam2_pos {x y : ℂ} {v : ℂ × ℂ} (h : 0 < g1wLam2 x y v) :
    v.2 = 0 ∧ g1wbRho x y * ‖v.1‖ ≤ 1 :=
  ⟨((g1wLam2_pos_iff x y v).1 h).1,
    g1wbRho_mul_norm_le_of_g1wLam_pos ((g1wLam2_pos_iff x y v).1 h).2⟩

/-- Total weight `1`. -/
theorem finsum_g1wLam2 (x y : ℂ) : ∑ᶠ v, g1wLam2 x y v = 1 := by
  have hinj : Injective fun a : ℂ => (a, (0 : ℂ)) := fun a b h => congrArg Prod.fst h
  rw [← finsum_g1wLam x y]
  have h1 : ∀ a, g1wLam x y a = g1wLam2 x y (a, 0) := fun a => (if_pos rfl).symm
  rw [finsum_congr h1, ← finsum_mem_range hinj (f := g1wLam2 x y)]
  classical
  refine finsum_congr fun v => ?_
  rw [finsum_eq_if]
  split_ifs with hv
  · rfl
  · exact if_neg fun h2 => hv ⟨v.1, Prod.ext rfl h2.symm⟩

/-- **The section `f(z, w) = (0, w)` meets the multisection** over `s_i(z)` iff `w = 0` and
`z² = 1` (`i = 0`), `z³ = 1` (`i = 1`). -/
theorem g1wLam2_section_pos_iff (i : Fin 2) (z w : ℂ) :
    0 < g1wLam2 (g1wbSl i z).1 (g1wbSl i z).2 (0, w) ↔ w = 0 ∧ z ^ g1wbExp i = 1 := by
  rw [g1wLam2_pos_iff]
  exact and_congr_right fun _ => g1wLam_zero_pos_slice_iff i z

open scoped Classical in
/-- **The weight of `f(z, w)`**: `2/24` at the zeros, `0` elsewhere. -/
theorem g1wLam2_section (i : Fin 2) (z w : ℂ) :
    g1wLam2 (g1wbSl i z).1 (g1wbSl i z).2 (0, w) =
      if w = 0 ∧ z ^ g1wbExp i = 1 then 2 / 24 else 0 := by
  unfold g1wLam2
  change (if w = 0 then g1wLam _ _ 0 else 0) = _
  rw [g1wLam_zero_slice]
  by_cases hw : w = 0 <;> by_cases hz : z ^ g1wbExp i = 1 <;> simp [hw, hz]

/-- `f(z, w) = (s, 0)` iff `s = 0` and `w = 0`. -/
theorem g1wb_section_eq_branch_iff (s w : ℂ) : ((0 : ℂ), w) = (s, 0) ↔ s = 0 ∧ w = 0 := by
  rw [Prod.mk.injEq]
  exact and_congr_left' eq_comm

/-! ### Real coordinates -/

/-- A map `f : ℂ → ℂ` read on `ℝ²`. -/
def g1wbReal (f : ℂ → ℂ) : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => cE.symm (f (cE x))

theorem cE_g1wbReal (f : ℂ → ℂ) (x : Fin 2 → ℝ) : cE (g1wbReal f x) = f (cE x) :=
  cE.apply_symm_apply _

theorem g1wbReal_eq_zero_iff (f : ℂ → ℂ) (x : Fin 2 → ℝ) : g1wbReal f x = 0 ↔ f (cE x) = 0 :=
  cE.symm.map_eq_zero_iff

/-- Conjugation with a linear isomorphism keeps bijectivity and the determinant. -/
theorem g1wb_conj_bijective_det {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : F ≃L[ℝ] E) {L : E →L[ℝ] E} (hL : Bijective L)
    (hd : LinearMap.det (L : E →ₗ[ℝ] E) < 0) :
    Bijective ((e.symm : E →L[ℝ] F).comp (L.comp (e : F →L[ℝ] E))) ∧
      LinearMap.det ((e.symm : E →L[ℝ] F).comp (L.comp (e : F →L[ℝ] E)) : F →ₗ[ℝ] F) < 0 := by
  refine ⟨e.symm.bijective.comp (hL.comp e.bijective), ?_⟩
  have h := LinearMap.det_conj (L : E →ₗ[ℝ] E) e.symm.toLinearEquiv
  rw [← h] at hd
  exact hd

/-- The derivative of a map read in linear coordinates. -/
theorem g1wb_hasFDerivAt_conj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : F ≃L[ℝ] E) {g : E → E} {L : E →L[ℝ] E} {p : F}
    (h : HasFDerivAt g L (e p)) :
    HasFDerivAt (fun p => e.symm (g (e p)))
      ((e.symm : E →L[ℝ] F).comp (L.comp (e : F →L[ℝ] E))) p :=
  e.symm.hasFDerivAt.comp p (h.comp p e.hasFDerivAt)

namespace G1wbRep

variable {ι : Type*} [Fintype ι] {i : Fin 2} {V : Set ℂ} {σ : ι → ℂ → ℂ}

open scoped Classical in
/-- **The representation with values in `ℂ²`**: the branches `(σ_l, 0)` with weights `1/24`. -/
theorem rep2 (h : G1wbRep i V σ) {z : ℂ} (hz : z ∈ V) (v : ℂ × ℂ) :
    g1wLam2 (g1wbSl i z).1 (g1wbSl i z).2 v =
      ∑ l, if v = (σ l z, 0) then (1 / 24 : ℚ≥0) else 0 := by
  unfold g1wLam2
  split_ifs with h2
  · rw [h.rep z hz]
    refine Finset.sum_congr rfl fun l _ => if_congr ?_ rfl rfl
    exact ⟨fun h1 => Prod.ext h1 h2, fun h1 => congrArg Prod.fst h1⟩
  · refine (Finset.sum_eq_zero fun l _ => if_neg fun h1 => h2 ?_).symm
    rw [h1]

/-- **The branches on `ℝ²` are smooth.** -/
theorem contDiff_real (h : G1wbRep i V σ) (l : ι) : ContDiff ℝ ∞ (g1wbReal (σ l)) :=
  cE.symm.contDiff.comp ((h.smooth l).comp cE.contDiff)

/-- **The derivative on `ℝ²` of a vanishing branch** is bijective with negative determinant. -/
theorem fderiv_real_zero (h : G1wbRep i V σ) {x : Fin 2 → ℝ} (hx : cE x ∈ V) {l : ι}
    (h0 : g1wbReal (σ l) x = 0) :
    Bijective (fderiv ℝ (g1wbReal (σ l)) x) ∧
      LinearMap.det (fderiv ℝ (g1wbReal (σ l)) x : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) < 0 := by
  obtain ⟨c, hc, hd⟩ := h.deriv _ hx l ((g1wbReal_eq_zero_iff _ x).1 h0)
  have h1 : HasFDerivAt (g1wbReal (σ l)) _ x := g1wb_hasFDerivAt_conj cE hd
  rw [h1.fderiv]
  exact g1wb_conj_bijective_det cE (bijective_g1wbConjMul hc) (det_g1wbConjMul_neg hc)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : F ≃L[ℝ] ℂ × ℂ)

/-- **The branch `(z, w) ↦ (σ_l(z), 0)` is smooth** in every system of linear coordinates. -/
theorem contDiff_branch (h : G1wbRep i V σ) (l : ι) :
    ContDiff ℝ ∞ fun p : F => e.symm (σ l (e p).1, 0) :=
  e.symm.contDiff.comp
    (((h.smooth l).comp (contDiff_fst.comp e.contDiff)).prodMk contDiff_const)

/-- **The derivative of `f - (σ_l, 0)`**, `f(z, w) = (0, w)`, at a zero of `σ_l`, in linear
coordinates `e : F ≃ ℂ²`: bijective with negative determinant. -/
theorem fderiv_sub_branch (h : G1wbRep i V σ) {p : F} (hp : (e p).1 ∈ V) {l : ι}
    (h0 : σ l (e p).1 = 0) :
    Bijective (fderiv ℝ (fun p : F => e.symm (0, (e p).2) - e.symm (σ l (e p).1, 0)) p) ∧
      LinearMap.det (fderiv ℝ (fun p : F => e.symm (0, (e p).2) - e.symm (σ l (e p).1, 0)) p :
        F →ₗ[ℝ] F) < 0 := by
  obtain ⟨c, hc, hd⟩ := h.hasFDerivAt_prod_neg hp h0 (e p).2
  have he : (fun p : F => e.symm (0, (e p).2) - e.symm (σ l (e p).1, 0)) =
      fun p => e.symm (-σ l (e p).1, (e p).2) := by
    funext q
    rw [← map_sub, Prod.mk_sub_mk, zero_sub, sub_zero]
  have h1 := g1wb_hasFDerivAt_conj e (p := p) hd
  rw [he, h1.fderiv]
  exact g1wb_conj_bijective_det e (bijective_g1wbConjProd hc) (det_g1wbConjProd_neg hc)

end G1wbRep

end GWMemoir
