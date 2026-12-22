import GWMemoir.P1BunX11

/-!
# The pieces of a fibre map on a neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.57 (pp. 57–58) and Lemma 3.17 (pp. 72–74).  On a neck a map of the domain is
`N(σ(c + ε x)) = σ(c' + ε ψ(x))`, `σ` the polar coordinates, `ε = ±1`.  A change `g` of the target
is read in the chart at `e₂`.  This file writes the form `Γ(E') dg K(E) L(dN ∂_s)` in terms of the
values of the `J₀`-anti-linear form `L` on `∂_s`.

* `p1bxFc`: the coefficients; **`p1bx12_tcc`**: `dg` in the chart;
* **`p1bx12_side`**: the value at a point;
* **`p1bx12_dN`**: the derivative of the domain map on `∂_s`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The target change -/

section Target

/-- **The coefficients of the target change** `G = φ g φ⁻¹`: `crd_i(DG(v) e_j)` for `d = 0`,
`crd_i(DG(v)(-J₀ e_j))` for `d = 1`. -/
def p1bxFc (Ge : E2 → E2) (d : Fin 2) (i j : NN) (y : Fin 2 → ℝ) : ℝ :=
  crd i (_root_.fderiv ℝ Ge (p1nexV y)
    (if d = 0 then Module.finBasis ℝ E2 j else -p1ncJ0 (Module.finBasis ℝ E2 j)))

lemma contDiff_p1bxFc {Ge : E2 → E2} (hG : ContDiff ℝ ∞ Ge) (d : Fin 2) (i j : NN) :
    ContDiff ℝ ∞ (p1bxFc Ge d i j) :=
  (crdL (E := E2) i).contDiff.comp
    (((hG.fderiv_right (m := ∞) (by simp)).comp contDiff_p1nexV).clm_apply contDiff_const)

/-- **`G` is `g` in the chart at `e₂`**, on `O`. -/
structure P1bxTg (g : S2 → S2) (O : Set E2) (Ge : E2 → E2) : Prop where
  isOpen : IsOpen O
  smooth : ContDiff ℝ ∞ Ge
  src : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source
  eq : ∀ v ∈ O, Ge v = φp (g ((φp).symm v))

/-- **`dg` in the chart at `e₂`.** -/
theorem p1bx12_tcc (g : HolAutS2) {O : Set E2} {Ge : E2 → E2} (h : P1bxTg g.φ O Ge) {q : S2}
    (hq : q ∈ (φp).source) (hO : φp q ∈ O) (v : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (g.φ q) (pt 2 : S2) (g.φ q)
      (g.d q (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q v)) = _root_.fderiv ℝ Ge (φp q) v := by
  have hgq : g.φ q ∈ (φp).source := by
    have := h.src _ hO
    rwa [(φp).left_inv hq] at this
  have hφd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φp) q := s2_mdifferentiableAt_chart _ _ hq
  have hφd' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φp) (g.φ q) :=
    s2_mdifferentiableAt_chart _ _ hgq
  have hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ q := g.smooth_φ.mdifferentiableAt (by simp)
  have hGe : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Ge (φp q) :=
    (h.smooth.differentiable (by simp) _).mdifferentiableAt
  have hev : (φp : S2 → E2) ∘ g.φ =ᶠ[𝓝 q] Ge ∘ φp := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hq,
      hφd.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hO)] with y h1 h2
    change φp (g.φ y) = Ge (φp y)
    rw [h.eq _ h2, (φp).left_inv h1]
  have e1 := mfderiv_comp q hφd' hg
  have e2 := mfderiv_comp q hGe hφd
  rw [mfderiv_extChartAt_eq_tcc (pt 2 : S2) hgq] at e1
  rw [mfderiv_extChartAt_eq_tcc (pt 2 : S2) hq, mfderiv_eq_fderiv] at e2
  have e3 := (e1.symm.trans hev.mfderiv_eq).trans e2
  have e4 := congrArg (fun T : E2 →L[ℝ] E2 =>
    T (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q v)) e3
  refine e4.trans ?_
  change _root_.fderiv ℝ Ge (φp q) (tangentCoordChange 𝓘(ℝ, E2) q (pt 2 : S2) q
    (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q v)) = _
  rw [s2_tcc_inv' _ _ hq]

/-- **The value at a point** of the neck: `q = E`, `L` the `J₀`-form at the image point,
`n = d₀ ∂_s + d₁ j ∂_s` the image of `∂_s`. -/
theorem p1bx12_side (g : HolAutS2) {O : Set E2} {Ge : E2 → E2} (h : P1bxTg g.φ O Ge) {q : S2}
    (hq : q ∈ (φp).source) (hO : φp q ∈ O) {L : E2 →L[ℝ] E2} {y : S2} {u n : E2} {d : Fin 2 → ℝ}
    (hL : p1ncJ0 (L u) = -(L (jStdMap y u))) (hn : n = d 0 • u + d 1 • jStdMap y u) (i : NN) :
    crd i (tangentCoordChange 𝓘(ℝ, E2) (g.φ q) (pt 2 : S2) (g.φ q)
      (g.d q (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q (L n)))) =
      ∑ dj : Fin 2 × NN, d dj.1 * (p1bxFc Ge dj.1 i dj.2 (p1nexC (φp q)) * crd dj.2 (L u)) := by
  rw [p1bx12_tcc g h hq hO, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  have hs : ∀ T : E2 →L[ℝ] E2, crd i (T (L u)) =
      ∑ j, crd i (T (Module.finBasis ℝ E2 j)) * crd j (L u) := fun T => by
    conv_lhs => rw [← (Module.finBasis ℝ E2).sum_repr (L u)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    rfl
  have h1 := hs (_root_.fderiv ℝ Ge (φp q))
  have h2 := hs ((_root_.fderiv ℝ Ge (φp q)).comp (-p1ncJ0))
  have e : L n = d 0 • L u + d 1 • (-p1ncJ0 (L u)) := by
    rw [hn, map_add, map_smul, map_smul, hL, neg_neg]
  rw [e, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h2' : crd i (_root_.fderiv ℝ Ge (φp q) (-p1ncJ0 (L u))) = _ := h2
  rw [h1, h2', Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · rw [p1bxFc, p1nexV_C, if_pos rfl]
  · rw [p1bxFc, p1nexV_C, if_neg one_ne_zero]; rfl

end Target

/-! ## 2. The domain map -/

section Domain

/-- **The derivative of the domain map along `∂_s`** on a neck. -/
theorem p1bx12_dN (N : S2D) {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiff ℝ ∞ ψ) {ε : ℝ} (hε : ε ≠ 0)
    (c c' x : ℝ × ℝ) (h : ∀ᶠ s in 𝓝 x.1, N (zyPS (c + ε • (s, x.2))) = zyPS (c' + ε • ψ (s, x.2))) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (zyPS (c + ε • x)) (zyDS (c + ε • x)) =
      (_root_.fderiv ℝ ψ x (1, 0)).1 • zyDS (c' + ε • ψ x) +
        (_root_.fderiv ℝ ψ x (1, 0)).2 • jStdMap (zyPS (c' + ε • ψ x)) (zyDS (c' + ε • ψ x)) := by
  set l : ℝ → ℝ × ℝ := fun s => c + ε • (s, x.2) with hl
  set r : ℝ → ℝ × ℝ := fun s => c' + ε • ψ (s, x.2) with hr
  have hi : HasFDerivAt (fun s : ℝ => ((s, x.2) : ℝ × ℝ))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) x.1 :=
    (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1)
  have hld : HasFDerivAt l (ε • ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) x.1 :=
    (hi.const_smul ε).const_add c
  have hψd : HasFDerivAt ψ (_root_.fderiv ℝ ψ x) ((fun s : ℝ => ((s, x.2) : ℝ × ℝ)) x.1) :=
    (hψ.differentiable (by simp) x).hasFDerivAt
  have hrd : HasFDerivAt r (ε • ((_root_.fderiv ℝ ψ x).comp
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)))) x.1 :=
    ((hψd.comp x.1 hi).const_smul ε).const_add c'
  have hev : (N : S2 → S2) ∘ zyPS ∘ l =ᶠ[𝓝 x.1] zyPS ∘ r := h
  have hN : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) N ((zyPS ∘ l) x.1) :=
    N.contMDiff.mdifferentiableAt (by simp)
  have hlm := hld.differentiableAt.mdifferentiableAt
  have hrm := hrd.differentiableAt.mdifferentiableAt
  have e1 := mfderiv_comp x.1 hN ((zy_mdiff_PS (l x.1)).comp x.1 hlm)
  have e2 := mfderiv_comp x.1 (zy_mdiff_PS (l x.1)) hlm
  have e3 := mfderiv_comp x.1 (zy_mdiff_PS (r x.1)) hrm
  rw [mfderiv_eq_fderiv, hld.fderiv] at e2
  rw [mfderiv_eq_fderiv, hrd.fderiv] at e3
  have e4 := (e1.symm.trans hev.mfderiv_eq).trans e3
  rw [e2] at e4
  have e5 := congrArg (fun T : ℝ →L[ℝ] E2 => T 1) e4
  set w : ℝ × ℝ := _root_.fderiv ℝ ψ x (1, 0) with hw
  have e6 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (zyPS (c + ε • x)) : E2 →L[ℝ] E2)
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS (c + ε • x) : ℝ × ℝ →L[ℝ] E2) (ε • ((1 : ℝ), (0 : ℝ)))) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS (c' + ε • ψ x) : ℝ × ℝ →L[ℝ] E2) (ε • w) := e5
  have lin : ∀ (T : E2 →L[ℝ] E2) (P Q : ℝ × ℝ →L[ℝ] E2) (e v : ℝ × ℝ), T (P (ε • e)) = Q (ε • v) →
      T (P e) = v.1 • Q (1, 0) + v.2 • Q (0, 1) := fun T P Q e v H => by
    rw [map_smul, map_smul, map_smul] at H
    have h8 : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    refine (smul_right_injective E2 hε H).trans ?_
    conv_lhs => rw [h8]
    rw [map_add, map_smul, map_smul]
  refine (lin _ _ _ _ _ e6).trans ?_
  exact congrArg (fun v : E2 => w.1 • zyDS (c' + ε • ψ x) + w.2 • v) (p1bx11_DT (c' + ε • ψ x))

end Domain

end GWMemoir
