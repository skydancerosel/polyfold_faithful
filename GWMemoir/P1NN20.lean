import GWMemoir.P1NN19
import GWMemoir.P1NSmTo14
import GWMemoir.P1MobCompMRd

/-!
# Two ghost-bubble charts of one stratum: the coefficients of the main-sphere part

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), Proposition 4.12 and Theorem 5.7 (the composition
with smooth functions, pp. 107, 164–169), for the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over `a = 0` the new section of the transition on the main sphere is
`η'(y) = ex_y⁻¹(g(ex_{μ y} η(μ y)))`, `μ = μ_q` the domain map, `g = M_{c'}⁻¹ M_c`, `ex = p1NLoc`.
The moved sections `A = ψ ι η ∘ μ` (`GWMemoir.P1NN17`) and `Z = φ_B ζ ∘ μ + …`
(`GWMemoir.P1NN18`) read `η(μ y)` away from the node and near the node.  As in
`GWMemoir.P1NSmTo8`/`P1NSmTo10` for the chart map to the smooth chart, the point `ex_{μ y} η(μ y)`
is one formula in `ℝ³`,

  `K(y', A, Z) = (1 − θ(y')) p1lG(c(y'), y', A) + θ(y') ι φ⁻¹(φ(y') + Z)`  (`p1nnKE`),

`θ = cut(1/2, 4/5)` of the height, `φ` the chart of `S²` at `e₂`, and the section `η'` read in a
chart `ψ` at `z` is `Γ_{y → z} ex_y⁻¹(Y)`, `Y = g(N K)`, a formula in `ℝ³` (`p1nnRdM`, `p1nnRdM_eq`).

* `p1nnEnc`, `p1nnPtOf`, `p1nnLamOf`, `p1nnAOf`, `p1nnZOf`: the readings of a point of the
  coefficients (`ℝ² ⊕ ℝ² ⊕ (ℝ³)³`, the parameter `κ ∈ ℂ` encoded in `ℝ²`);
* `contMDiffAt_p1nnKE`: `K` is `C^∞` in `(y', A, Z)`;
* `p1nnYp`, `p1nnKd`, `p1nnYd`, `p1nnInd`, `p1nnXiM`: the moved point, `K`, `Y`, `1 + ⟪c(y), Y⟫`
  and the reading, at a point `(κ, x, A, Z)`; `contDiffAt_p1nnRdM`, `contMDiffAt_p1nnXiM`;
* **`contDiff_p1nnGc`**, **`p1nnCoef`**: the coefficients
  `χ(p) ρ(λ) ρ_K(|K|²) σ_m(1 + ⟪c(y), Y⟫) e_k*(reading)` as a `P1nsCoef` (`ρ` supported where
  `Q_f(κ) ≠ e₀, e₂`);
* **`p1nn_SB_isRep`**: on inputs representing `A`, `ι Z`, with `ρ = 1` at `κ`, `|K| = 1` and the
  margin `1 + ⟪c(y), Y(y)⟫ ≥ 2m`, the output blocks of the composition operator represent
  `y ↦ ex_y⁻¹(g(N K(μ y, A(y), Z(y))))`;
* **`p1nnKE_act`**, **`norm_p1nnKE_act`**: at the actual moved sections, `K = ι ex_{μ y} η(μ y)`
  where the height of `μ y` is `≤ h₁` (polar coordinate `≥ 3`), and `|K| = 1` everywhere;
* `p1nn_coef_witness`: the hypotheses on `ρ` hold for `ρ = 0`, and `g = id` is smooth.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Readings -/

section Read

lemma p1nn_finrank2 : Module.finrank ℝ ℂ = Module.finrank ℝ (Fin 2 → ℝ) := by
  rw [Complex.finrank_real_complex, Module.finrank_fin_fun]

/-- **A linear identification of `ℂ` with `ℝ²`.** -/
def p1nnEnc : ℂ ≃L[ℝ] (Fin 2 → ℝ) :=
  (LinearEquiv.ofFinrankEq _ _ p1nn_finrank2).toContinuousLinearEquiv

/-- The space of the points of the coefficients with two parameters. -/
abbrev P1nnPS := Fin 2 ⊕ P1nsIx 2 → ℝ

/-- The strip point `p`. -/
def p1nnPtOf : P1nnPS →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj (Sum.inl 0)).prod (ContinuousLinearMap.proj (Sum.inl 1))

/-- The parameters `λ ∈ ℝ²`. -/
def p1nnLamOf : P1nnPS →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inr (Sum.inl j))

/-- The first section, read in `ℝ³`. -/
def p1nnAOf : P1nnPS →L[ℝ] E3 :=
  ∑ l : Fin (Module.finrank ℝ E3),
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ P1nsIx 2 => ℝ)
      (Sum.inr (Sum.inr (0, l)))).smulRight (Module.finBasis ℝ E3 l)

/-- The second section, read in `ℝ²` through the first two coordinates of `ℝ³`. -/
def p1nnZOf : P1nnPS →L[ℝ] E2 :=
  ∑ l : Fin (Module.finrank ℝ E2),
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ P1nsIx 2 => ℝ)
      (Sum.inr (Sum.inr (1, Fin.castLE p1ns_finrank_le l)))).smulRight (Module.finBasis ℝ E2 l)

lemma p1nnAOf_eq (P : P1nnPS) {A : E3}
    (h : ∀ l, P (Sum.inr (Sum.inr (0, l))) = crd l A) : p1nnAOf P = A := by
  simp only [p1nnAOf, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, h]
  exact (Module.finBasis ℝ E3).sum_repr A

lemma p1nnZOf_eq (P : P1nnPS) {Z : E2}
    (h : ∀ l, P (Sum.inr (Sum.inr (1, l))) = crd l (p1nsI23 Z)) : p1nnZOf P = Z := by
  simp only [p1nnZOf, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, h]
  have e : ∀ l : Fin (Module.finrank ℝ E2),
      crd (Fin.castLE p1ns_finrank_le l : Fin (Module.finrank ℝ E3)) (p1nsI23 Z) = crd l Z :=
    fun l => crd_p1nsI23_castLE l Z
  simp only [e]
  exact (Module.finBasis ℝ E2).sum_repr Z

end Read

/-! ## 2. The point `ex_{y'} η(y')` by one formula in `ℝ³` -/

section Blend

/-- The point `φ⁻¹(φ(y) + Z)` of the chart at `e₂`. -/
def p1nnNk (y : S2) (Z : E2) : S2 := (φ₂).symm (φ₂ y + Z)

/-- **The point by one formula in `ℝ³`**:
`(1 − θ(y)) p1lG(c(y), y, A) + θ(y) ι φ⁻¹(φ(y) + Z)`. -/
def p1nnKE (y : S2) (A : E3) (Z : E2) : E3 :=
  (1 - p1nsTht y) • p1lG (p1lCen (y : E3)) y A + p1nsTht y • ((p1nnNk y Z : S2) : E3)

/-- **The neck term is `C^∞`** in `(y, Z)`. -/
theorem contMDiffAt_p1nn_neckTerm (y : S2) (Z : E2) :
    ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E3) ∞
      (fun q : S2 × E2 => p1nsTht q.1 • ((p1nnNk q.1 q.2 : S2) : E3)) (y, Z) := by
  by_cases hy : y = -pt 2
  · have hlt : p1nsHt y < 1 / 2 := by rw [hy, p1nsHt_neg_two]; norm_num
    have hev : ∀ᶠ q : S2 × E2 in 𝓝 (y, Z), p1nsHt q.1 < 1 / 2 :=
      ((contMDiff_p1nsHt.continuous.comp continuous_fst).continuousAt
        (x := (y, Z))).eventually_lt continuousAt_const hlt
    refine (contMDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq
    rw [p1nsTht, p1nsCut_eq_zero (by norm_num) hq.le, zero_smul]
  · have hs : y ∈ (chartAt E2 (pt 2 : S2)).source := by
      have h := p1ns_mem_source (x := (pt 2 : S2)) hy
      rwa [extChartAt_source] at h
    have hφ : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun q : S2 × E2 => φ₂ q.1) (y, Z) :=
      (contMDiffAt_extChartAt' (n := ∞) hs).comp _ contMDiffAt_fst
    have hsnd : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun q : S2 × E2 => q.2) (y, Z) := contMDiffAt_snd
    have hin := hφ.add hsnd
    have hk : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E3) ∞
        (fun q : S2 × E2 => ((p1nnNk q.1 q.2 : S2) : E3)) (y, Z) :=
      (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp _
        ((contMDiff_s2_symm (pt 2 : S2)).contMDiffAt.comp _ hin)
    have hθ : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ) ∞
        (fun q : S2 × E2 => p1nsTht q.1) (y, Z) :=
      (contMDiff_p1nsCut _ _).contMDiffAt.comp _ contMDiffAt_fst
    exact hθ.smul hk

/-- **`K` is jointly `C^∞`** in `(y, A, Z)`. -/
theorem contMDiffAt_p1nnKE (y : S2) (A : E3) (Z : E2) :
    ContMDiffAt (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E3) ∞
      (fun q : S2 × E3 × E2 => p1nnKE q.1 q.2.1 q.2.2) (y, A, Z) := by
  have hp1 : ContMDiffAt (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))) (𝓘(ℝ, E2).prod 𝓘(ℝ, E3)) ∞
      (fun q : S2 × E3 × E2 => (q.1, q.2.1)) (y, A, Z) :=
    contMDiffAt_fst.prodMk (contMDiffAt_fst.comp _ contMDiffAt_snd)
  have hp2 : ContMDiffAt (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) ∞
      (fun q : S2 × E3 × E2 => (q.1, q.2.2)) (y, A, Z) :=
    contMDiffAt_fst.prodMk (contMDiffAt_snd.comp _ contMDiffAt_snd)
  have h1 := ContMDiffAt.comp (I' := 𝓘(ℝ, E2).prod 𝓘(ℝ, E3))
    (g := fun q : S2 × E3 => (1 - p1nsTht q.1) • p1lG (p1lCen (q.1 : E3)) q.1 q.2)
    (f := fun q : S2 × E3 × E2 => (q.1, q.2.1)) (y, A, Z)
    (contMDiffAt_p1ns_farTerm y A) hp1
  have h2 := ContMDiffAt.comp (I' := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2))
    (g := fun q : S2 × E2 => p1nsTht q.1 • ((p1nnNk q.1 q.2 : S2) : E3))
    (f := fun q : S2 × E3 × E2 => (q.1, q.2.2)) (y, A, Z)
    (contMDiffAt_p1nn_neckTerm y Z) hp2
  exact h1.add h2

end Blend

/-! ## 3. The pointwise map at a point `(κ, x, A, Z)` -/

section Point

variable (Qf : ℂ → S2) (gf : S2 → S2) (z : S2)

/-- The moved point `μ_{Q_f(κ)}(ψ_z⁻¹ x)`. -/
def p1nnYp (d : ℂ × E2 × E3 × E2) : S2 :=
  p1nnMuQ Qf d.1 ((extChartAt 𝓘(ℝ, E2) z).symm d.2.1)

/-- The point `K` at `(κ, x, A, Z)`. -/
def p1nnKd (d : ℂ × E2 × E3 × E2) : E3 := p1nnKE (p1nnYp Qf z d) d.2.2.1 d.2.2.2

/-- The target point `Y = g(N K)` in `ℝ³`. -/
def p1nnYd (d : ℂ × E2 × E3 × E2) : E3 := ((gf (retr (p1nnKd Qf z d)) : S2) : E3)

/-- The quantity `1 + ⟪c(y), Y⟫`, `y = ψ_z⁻¹ x`. -/
def p1nnInd (d : ℂ × E2 × E3 × E2) : ℝ := 1 + inner ℝ (mmCn z d.2.1) (p1nnYd Qf gf z d)

/-- **`Γ_{y → z} ex_y⁻¹(Y)` in `ℝ³`**, `y = ψ_z⁻¹ x`. -/
def p1nnRdM (x : E2) (Y : E3) : E2 :=
  lbM z x (mmSD (mmCn z x, p1lS (mmCn z x) (s2Inc z x),
    p1lS (mmCn z x) Y - p1lS (mmCn z x) (s2Inc z x)))

/-- The reading of the new section at `(κ, x, A, Z)`. -/
def p1nnXiM (d : ℂ × E2 × E3 × E2) : E2 := p1nnRdM z d.2.1 (p1nnYd Qf gf z d)

/-- **The formula of `p1nnRdM`**: `p1nnRdM z x Y = Γ_{y → z} ex_y⁻¹(Y)`, `y = ψ_z⁻¹ x`. -/
lemma p1nnRdM_eq (x : E2) (Y : S2) :
    p1nnRdM z x Y = tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
      ((extChartAt 𝓘(ℝ, E2) z).symm x) (p1NLocInv ((extChartAt 𝓘(ℝ, E2) z).symm x) Y) := by
  rw [p1nnRdM, lbM_eq_tcc]
  rfl

/-- **`p1nnRdM` is `C^∞`** where `1 + ⟪c(y), Y⟫ ≠ 0`. -/
theorem contDiffAt_p1nnRdM {x : E2} {Y : E3} (h : 1 + inner ℝ (mmCn z x) Y ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : E2 × E3 => p1nnRdM z w.1 w.2) (x, Y) := by
  have hCn : ContDiffAt ℝ ∞ (fun w : E2 × E3 => mmCn z w.1) (x, Y) :=
    ContDiffAt.comp (g := mmCn z) (f := fun w : E2 × E3 => w.1) (x, Y) (contDiffAt_mmCn z x)
      contDiff_fst.contDiffAt
  have hQ : ContDiffAt ℝ ∞ (fun w : E2 × E3 => s2Inc z w.1) (x, Y) :=
    ((contDiff_s2Inc z).comp contDiff_fst).contDiffAt
  have hS1 : ContDiffAt ℝ ∞ (fun w : E2 × E3 => p1lS (mmCn z w.1) (s2Inc z w.1)) (x, Y) :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun w : E2 × E3 => (mmCn z w.1, s2Inc z w.1)) (x, Y)
      (contDiffAt_p1lS (q := (mmCn z x, s2Inc z x)) (mmCn_ne z _)) (hCn.prodMk hQ)
  have hS2 : ContDiffAt ℝ ∞ (fun w : E2 × E3 => p1lS (mmCn z w.1) w.2) (x, Y) :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun w : E2 × E3 => (mmCn z w.1, w.2)) (x, Y)
      (contDiffAt_p1lS (q := (mmCn z x, Y)) h) (hCn.prodMk contDiffAt_snd)
  have hSD := contDiff_mmSD.contDiffAt.comp (x, Y) (hCn.prodMk (hS1.prodMk (hS2.sub hS1)))
  exact (((contDiff_lbM z).comp contDiff_fst).contDiffAt).clm_apply hSD

variable {Qf} (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf) {gf}
  (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf)

/-- The model of the space `ℂ × ℝ² × ℝ³ × ℝ²` of the points `(κ, x, A, Z)`. -/
abbrev p1nnIM : ModelWithCorners ℝ (ℂ × E2 × E3 × E2)
    (ModelProd ℂ (ModelProd E2 (ModelProd E3 E2))) :=
  𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))

lemma p1nnYp_eq : p1nnYp Qf z = (fun q : ℂ × S2 => p1Mob (p1nnConfT (Qf q.1)) q.2) ∘
    (fun d : ℂ × E2 × E3 × E2 => (d.1, (extChartAt 𝓘(ℝ, E2) z).symm d.2.1)) :=
  funext fun d => p1nnMuQ_apply d.1 _

include hQ in
/-- The moved point is `C^∞` where `Q_f(κ) ≠ e₀, e₂`. -/
theorem contMDiffAt_p1nnYp {d : ℂ × E2 × E3 × E2} (hd : d.1 ∈ p1nnLamQ Qf) :
    ContMDiffAt p1nnIM 𝓘(ℝ, E2) ∞ (p1nnYp Qf z) d := by
  have hx : ContMDiffAt p1nnIM 𝓘(ℝ, E2) ∞ (fun d : ℂ × E2 × E3 × E2 => d.2.1) d :=
    contMDiffAt_fst.comp d contMDiffAt_snd
  have hpair : ContMDiffAt p1nnIM (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
      (fun d : ℂ × E2 × E3 × E2 => (d.1, (extChartAt 𝓘(ℝ, E2) z).symm d.2.1)) d :=
    contMDiffAt_fst.prodMk ((contMDiff_s2_symm z).contMDiffAt.comp d hx)
  have h : ContMDiffAt p1nnIM 𝓘(ℝ, E2) ∞
      ((fun q : ℂ × S2 => p1Mob (p1nnConfT (Qf q.1)) q.2) ∘
        (fun d : ℂ × E2 × E3 × E2 => (d.1, (extChartAt 𝓘(ℝ, E2) z).symm d.2.1))) d :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) d (contMDiffAt_p1nnMuQ hQ hd _) hpair
  rw [p1nnYp_eq]
  exact h

include hQ in
/-- `K` is `C^∞` in `(κ, x, A, Z)` where `Q_f(κ) ≠ e₀, e₂`. -/
theorem contMDiffAt_p1nnKd {d : ℂ × E2 × E3 × E2} (hd : d.1 ∈ p1nnLamQ Qf) :
    ContMDiffAt p1nnIM 𝓘(ℝ, E3) ∞ (p1nnKd Qf z) d := by
  have hA : ContMDiffAt p1nnIM 𝓘(ℝ, E3) ∞ (fun d : ℂ × E2 × E3 × E2 => d.2.2.1) d :=
    contMDiffAt_fst.comp d (contMDiffAt_snd.comp d contMDiffAt_snd)
  have hZ : ContMDiffAt p1nnIM 𝓘(ℝ, E2) ∞ (fun d : ℂ × E2 × E3 × E2 => d.2.2.2) d :=
    contMDiffAt_snd.comp d (contMDiffAt_snd.comp d contMDiffAt_snd)
  have hin : ContMDiffAt p1nnIM (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))) ∞
      (fun d : ℂ × E2 × E3 × E2 => (p1nnYp Qf z d, d.2.2.1, d.2.2.2)) d :=
    (contMDiffAt_p1nnYp z hQ hd).prodMk (hA.prodMk hZ)
  have h : ContMDiffAt p1nnIM 𝓘(ℝ, E3) ∞
      ((fun q : S2 × E3 × E2 => p1nnKE q.1 q.2.1 q.2.2) ∘
        (fun d : ℂ × E2 × E3 × E2 => (p1nnYp Qf z d, d.2.2.1, d.2.2.2))) d :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))) d
      (contMDiffAt_p1nnKE _ _ _) hin
  exact h

include hQ hg in
/-- `Y` is `C^∞` where `Q_f(κ) ≠ e₀, e₂` and `K ≠ 0`. -/
theorem contMDiffAt_p1nnYd {d : ℂ × E2 × E3 × E2} (hd : d.1 ∈ p1nnLamQ Qf)
    (hK : p1nnKd Qf z d ≠ 0) :
    ContMDiffAt p1nnIM 𝓘(ℝ, E3) ∞ (p1nnYd Qf gf z) d := by
  have hr := ContMDiffAt.comp d (ncM_contMDiffAt_retr hK) (contMDiffAt_p1nnKd z hQ hd)
  have hgr := ContMDiffAt.comp d hg.contMDiffAt hr
  exact (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp d hgr

include hQ hg in
/-- **The reading is `C^∞`** where `Q_f(κ) ≠ e₀, e₂`, `K ≠ 0` and `1 + ⟪c(y), Y⟫ ≠ 0`. -/
theorem contMDiffAt_p1nnXiM {d : ℂ × E2 × E3 × E2} (hd : d.1 ∈ p1nnLamQ Qf)
    (hK : p1nnKd Qf z d ≠ 0) (hI : p1nnInd Qf gf z d ≠ 0) :
    ContMDiffAt p1nnIM 𝓘(ℝ, E2) ∞ (p1nnXiM Qf gf z) d := by
  have hx : ContMDiffAt p1nnIM 𝓘(ℝ, E2) ∞ (fun d : ℂ × E2 × E3 × E2 => d.2.1) d :=
    contMDiffAt_fst.comp d contMDiffAt_snd
  have hw : ContMDiffAt p1nnIM 𝓘(ℝ, E2 × E3) ∞
      (fun d : ℂ × E2 × E3 × E2 => (d.2.1, p1nnYd Qf gf z d)) d :=
    hx.prodMk_space (contMDiffAt_p1nnYd z hQ hg hd hK)
  have h : ContMDiffAt p1nnIM 𝓘(ℝ, E2) ∞ ((fun w : E2 × E3 => p1nnRdM z w.1 w.2) ∘
      (fun d : ℂ × E2 × E3 × E2 => (d.2.1, p1nnYd Qf gf z d))) d :=
    ContMDiffAt.comp d (contDiffAt_p1nnRdM z hI).contMDiffAt hw
  exact h

include hQ hg in
lemma contMDiffAt_p1nnInd {d : ℂ × E2 × E3 × E2} (hd : d.1 ∈ p1nnLamQ Qf)
    (hK : p1nnKd Qf z d ≠ 0) : ContMDiffAt p1nnIM 𝓘(ℝ) ∞ (p1nnInd Qf gf z) d := by
  have hx : ContMDiffAt p1nnIM 𝓘(ℝ, E2) ∞ (fun d : ℂ × E2 × E3 × E2 => d.2.1) d :=
    contMDiffAt_fst.comp d contMDiffAt_snd
  have hCn : ContMDiffAt p1nnIM 𝓘(ℝ, E3) ∞ (fun d : ℂ × E2 × E3 × E2 => mmCn z d.2.1) d :=
    ContMDiffAt.comp (g := mmCn z) (f := fun d : ℂ × E2 × E3 × E2 => d.2.1) d
      (contDiffAt_mmCn z d.2.1).contMDiffAt hx
  have hpr : ContMDiffAt p1nnIM 𝓘(ℝ, E3 × E3) ∞
      (fun d : ℂ × E2 × E3 × E2 => (mmCn z d.2.1, p1nnYd Qf gf z d)) d :=
    hCn.prodMk_space (contMDiffAt_p1nnYd z hQ hg hd hK)
  have hinner : ContDiff ℝ ∞ fun w : E3 × E3 => 1 + inner ℝ w.1 w.2 :=
    contDiff_const.add (contDiff_fst.inner ℝ contDiff_snd)
  have h : ContMDiffAt p1nnIM 𝓘(ℝ) ∞ ((fun w : E3 × E3 => 1 + inner ℝ w.1 w.2) ∘
      (fun d : ℂ × E2 × E3 × E2 => (mmCn z d.2.1, p1nnYd Qf gf z d))) d :=
    hinner.contMDiff.contMDiffAt.comp d hpr
  exact h

end Point

/-! ## 4. The coefficients -/

section Coef

variable (Qf : ℂ → S2) (gf : S2 → S2) (z : S2) (ε : ℝ) (ρ : (Fin 2 → ℝ) → ℝ) (m : ℝ)

/-- The point `(κ, x, A, Z)` read from a point of the coefficients in the disc of centre `z` and
scale `ε`. -/
def p1nnData (P : P1nnPS) : ℂ × E2 × E3 × E2 :=
  (p1nnEnc.symm (p1nnLamOf P), p1nsPl z ε (p1nnPtOf P), p1nnAOf P, p1nnZOf P)

lemma contMDiffAt_p1nnData (P : P1nnPS) :
    ContMDiffAt 𝓘(ℝ, P1nnPS) p1nnIM ∞ (p1nnData z ε) P := by
  have ha : ContMDiffAt 𝓘(ℝ, P1nnPS) 𝓘(ℝ, ℂ) ∞ (fun P : P1nnPS => p1nnEnc.symm (p1nnLamOf P)) P :=
    (p1nnEnc.symm.contDiff.comp p1nnLamOf.contDiff).contMDiff.contMDiffAt
  have hx : ContMDiffAt 𝓘(ℝ, P1nnPS) 𝓘(ℝ, E2) ∞ (fun P : P1nnPS => p1nsPl z ε (p1nnPtOf P)) P :=
    ((contDiff_p1nsPl z ε).comp p1nnPtOf.contDiff).contMDiff.contMDiffAt
  have hA : ContMDiffAt 𝓘(ℝ, P1nnPS) 𝓘(ℝ, E3) ∞ (fun P : P1nnPS => p1nnAOf P) P :=
    p1nnAOf.contDiff.contMDiff.contMDiffAt
  have hZ : ContMDiffAt 𝓘(ℝ, P1nnPS) 𝓘(ℝ, E2) ∞ (fun P : P1nnPS => p1nnZOf P) P :=
    p1nnZOf.contDiff.contMDiff.contMDiffAt
  exact ha.prodMk (hx.prodMk (hA.prodMk hZ))

/-- The factor of the coefficient after `χ(p)`. -/
def p1nnGct (k : Fin (Module.finrank ℝ E2)) (P : P1nnPS) : ℝ :=
  ρ (p1nnLamOf P) * (p1nsRK (‖p1nnKd Qf z (p1nnData z ε P)‖ ^ 2) *
    (p1nsSig m (p1nnInd Qf gf z (p1nnData z ε P)) * crd k (p1nnXiM Qf gf z (p1nnData z ε P))))

/-- **The coefficient** in the disc of centre `z` and scale `ε`. -/
def p1nnGc (k : Fin (Module.finrank ℝ E2)) (P : P1nnPS) : ℝ :=
  chiP (p1nnPtOf P) * p1nnGct Qf gf z ε ρ m k P

lemma p1nnGc_zero (k : Fin (Module.finrank ℝ E2)) : p1nnGc Qf gf z ε ρ m k 0 = 0 := by
  rw [p1nnGc, map_zero, chiP_zero, zero_mul]

/-- The open set of the parameters whose point `Q_f(κ)` is neither `e₀` nor `e₂`. -/
def p1nnLamU : Set (Fin 2 → ℝ) := {l | p1nnEnc.symm l ∈ p1nnLamQ Qf}

lemma isOpen_p1nnLamU (hQc : Continuous Qf) : IsOpen (p1nnLamU Qf) :=
  (isOpen_p1nnLamQ hQc).preimage p1nnEnc.symm.continuous

/-- A function vanishing near the image of `P` under a continuous map vanishes near `P`. -/
lemma p1nn_eventually_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {P : X} (hf : ContinuousAt f P) {φ : Y → ℝ} (hφ : f P ∉ tsupport φ) (G : X → ℝ) :
    (fun P => φ (f P) * G P) =ᶠ[𝓝 P] 0 := by
  have h := (notMem_tsupport_iff_eventuallyEq.1 hφ).comp_tendsto hf
  filter_upwards [h] with P' hP'
  change φ (f P') * G P' = 0
  rw [show φ (f P') = 0 from hP', zero_mul]

variable {Qf gf ρ m}

/-- **The coefficient is `C^∞`** for a smooth `ρ` supported in `p1nnLamU` and `m > 0`. -/
theorem contDiff_p1nnGct (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf)
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nnLamU Qf) (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1nnGct Qf gf z ε ρ m k) := by
  refine contDiff_iff_contDiffAt.2 fun P => ?_
  by_cases h1 : p1nnLamOf P ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1nn_eventually_zero p1nnLamOf.continuous.continuousAt h1 _
  have hU : (p1nnData z ε P).1 ∈ p1nnLamQ Qf := hρs h1
  have hD := contMDiffAt_p1nnData z ε P
  have hK : ContDiffAt ℝ ∞ (fun P => p1nnKd Qf z (p1nnData z ε P)) P :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_p1nnKd z hQ hU).comp P hD)
  have hKc : ContinuousAt (fun P => ‖p1nnKd Qf z (p1nnData z ε P)‖ ^ 2) P :=
    (hK.continuousAt.norm).pow 2
  by_cases h2 : ‖p1nnKd Qf z (p1nnData z ε P)‖ ^ 2 ∈ tsupport p1nsRK
  swap
  · have e := p1nn_eventually_zero hKc h2 (fun P => p1nsSig m (p1nnInd Qf gf z
      (p1nnData z ε P)) * crd k (p1nnXiM Qf gf z (p1nnData z ε P)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1nnGct]
    rw [show p1nsRK (‖p1nnKd Qf z (p1nnData z ε P')‖ ^ 2) * _ = 0 from hP', mul_zero]
  have hK0 : p1nnKd Qf z (p1nnData z ε P) ≠ 0 := by
    intro h0
    have := tsupport_p1nsRK h2
    rw [h0, norm_zero] at this
    norm_num at this
  have hI : ContDiffAt ℝ ∞ (fun P => p1nnInd Qf gf z (p1nnData z ε P)) P :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_p1nnInd z hQ hg hU hK0).comp P hD)
  by_cases h3 : p1nnInd Qf gf z (p1nnData z ε P) ∈ tsupport (p1nsSig m)
  swap
  · have e := p1nn_eventually_zero hI.continuousAt h3
      (fun P => crd k (p1nnXiM Qf gf z (p1nnData z ε P)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1nnGct, show p1nsSig m (p1nnInd Qf gf z (p1nnData z ε P')) * _ = 0 from hP',
      mul_zero, mul_zero]
  have hI0 : p1nnInd Qf gf z (p1nnData z ε P) ≠ 0 :=
    (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hX : ContDiffAt ℝ ∞ (fun P => p1nnXiM Qf gf z (p1nnData z ε P)) P :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_p1nnXiM z hQ hg hU hK0 hI0).comp P hD)
  have hXc : ContDiffAt ℝ ∞ (fun P => crd k (p1nnXiM Qf gf z (p1nnData z ε P))) P :=
    (LinearMap.toContinuousLinearMap (crd k)).contDiff.contDiffAt.comp P hX
  have hρP : ContDiffAt ℝ ∞ (fun P => ρ (p1nnLamOf P)) P :=
    (hρ.comp p1nnLamOf.contDiff).contDiffAt
  have hKP : ContDiffAt ℝ ∞ (fun P => p1nsRK (‖p1nnKd Qf z (p1nnData z ε P)‖ ^ 2)) P :=
    contDiff_p1nsRK.contDiffAt.comp P (hK.norm_sq ℝ)
  have hIP : ContDiffAt ℝ ∞ (fun P => p1nsSig m (p1nnInd Qf gf z (p1nnData z ε P))) P :=
    (contDiff_p1nsSig m).contDiffAt.comp P hI
  exact hρP.mul (hKP.mul (hIP.mul hXc))

theorem contDiff_p1nnGc (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf)
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nnLamU Qf) (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1nnGc Qf gf z ε ρ m k) :=
  (contDiff_chiP.comp p1nnPtOf.contDiff).mul (contDiff_p1nnGct z ε hQ hg hρ hρs hm k)

/-- **The coefficients of the main-sphere part** as a `P1nsCoef`. -/
def p1nnCoef (As : SectionAtlas (E := E2) sphere3 ncMU) (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf)
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nnLamU Qf) (hm : 0 < m) : P1nsCoef As 2 where
  g i k := p1nnGc Qf gf (As.center i) (As.ε i) ρ m k
  cd i k := contDiff_p1nnGc (As.center i) (As.ε i) hQ hg hρ hρs hm k
  g0 i k := p1nnGc_zero Qf gf (As.center i) (As.ε i) ρ m k

end Coef

/-! ## 5. The output blocks -/

section Rep

variable {Qf : ℂ → S2} {gf : S2 → S2} {As : SectionAtlas (E := E2) sphere3 ncMU}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

/-- **The output blocks represent `ex⁻¹(g(N K))`**: for inputs `X = (κ, v₁, v₂, ·)` with
`v₁ ~ A`, `v₂ ~ ι Z`, `ρ(κ) = 1`, `|K(μ y, A(y), Z(y))| = 1` and `1 + ⟪c(y), Y(y)⟫ ≥ 2m` for all
`y`, the output blocks represent `y ↦ ex_y⁻¹(g(N K(μ y, A(y), Z(y))))`, `μ = μ_{Q_f(κ)}`. -/
theorem p1nn_SB_isRep (GB : GlueData (p1nsCst E3 As)) (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf)
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) {ρ : (Fin 2 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nnLamU Qf) {m : ℝ} (hm : 0 < m) {κ : ℂ} {Af : S2 → E3}
    {Zf : S2 → E2} {X : (p1nsX 2 As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin 2 → ℝ) = p1nnEnc κ)
    (hX1 : IsRep (A := p1nsCst E3 As) Af X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Zf y)) X.2.2.1)
    (hρ1 : ρ (p1nnEnc κ) = 1)
    (hK : ∀ y, ‖p1nnKE (p1nnMuQ Qf κ y) (Af y) (Zf y)‖ = 1)
    (hmar : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((gf (retr (p1nnKE (p1nnMuQ Qf κ y) (Af y) (Zf y))) : S2) : E3)) :
    IsRep (fun y : sphere3.S =>
        p1NLocInv y (gf (retr (p1nnKE (p1nnMuQ Qf κ y) (Af y) (Zf y)))))
      (p1nsSB GB δs h0s hmonos (p1nnCoef As hQ hg hρ hρs hm) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1nnCoef As hQ hg hρ hρs hm) 0 X (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX1 i l,
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX2 i l] with p hp h1p h2p
  change (H.val ((p1nsSB GB δs h0s hmonos _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp]
  set z := As.center i
  set ε := As.ε i
  set y := sphere3.discPt z ε p with hydef
  set Kf := fun y : S2 => p1nnKE (p1nnMuQ Qf κ y) (Af y) (Zf y) with hKf
  change discCut p * p1nnGc Qf gf z ε ρ m k _ =
    discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) y z y (p1NLocInv y (gf (retr (Kf y)))))
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin 2 → ℝ) (p1nsV X) i p with hPdef
  have hlam : p1nnLamOf P = p1nnEnc κ := by
    funext j
    change (X.1 : Fin 2 → ℝ) j * chiP p = _
    rw [hchi, mul_one, hXl]
  have hpt : p1nnPtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hAv : p1nnAOf P = Af y := by
    refine p1nnAOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h1p l, hchi, one_mul]
  have hZv : p1nnZOf P = Zf y := by
    refine p1nnZOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h2p l, hchi, one_mul]
  have hdata : p1nnData z ε P = (κ, p1nsPl z ε p, Af y, Zf y) := by
    unfold p1nnData
    rw [hlam, hpt, hAv, hZv, ContinuousLinearEquiv.symm_apply_apply]
  have hKd : p1nnKd Qf z (p1nnData z ε P) = Kf y := by
    rw [hdata]; rfl
  have hKn : ‖p1nnKd Qf z (p1nnData z ε P)‖ ^ 2 = 1 := by
    rw [hKd, hK y, one_pow]
  have hInd : 2 * m ≤ p1nnInd Qf gf z (p1nnData z ε P) := by
    unfold p1nnInd p1nnYd
    rw [hKd, hdata]
    exact hmar y
  have hval : crd k (p1nnXiM Qf gf z (p1nnData z ε P)) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) y z y (p1NLocInv y (gf (retr (Kf y))))) := by
    unfold p1nnXiM p1nnYd
    rw [hKd, hdata]
    exact congrArg (crd k) (p1nnRdM_eq z (p1nsPl z ε p) (gf (retr (Kf y))))
  unfold p1nnGc p1nnGct
  rw [hpt, hchi, hlam, hρ1, hKn, p1nsRK_one (by norm_num), p1nsSig_one hm hInd, hval]
  ring

end Rep

/-! ## 6. At the actual moved sections -/

section Act

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {Qf : ℂ → S2}

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- `φ_B = 1` at height `≤ h₁`. -/
lemma p1nnPhiB_eq_one {y : S2} (hy : p1nsHt y ≤ p1nnH1) : p1nnPhiB y = 1 := by
  change 1 - p1nsCut p1nnH1 ((1 + p1nnH1) / 2) y = 1
  rw [p1nsCut_eq_zero p1nnPhiB_lohi hy, sub_zero]

lemma p1nn_four_fifths_lt_h1 : (4 / 5 : ℝ) < p1nnH1 := by
  have he : Real.exp (-12 * Real.pi) < 1 / 9 := by
    have h1 : Real.exp (-12 * Real.pi) < Real.exp (-2 * Real.pi + -2 * Real.pi) :=
      Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    rw [Real.exp_add] at h1
    have h2 := p1ns_exp_lt
    have h3 := Real.exp_pos (-2 * Real.pi)
    nlinarith
  have hp := Real.exp_pos (-12 * Real.pi)
  rw [p1nnH1, lt_div_iff₀ (by linarith)]
  linarith

/-- **At the actual moved sections**: where the height of `μ y` is `≤ h₁`,
`K(μ y, A(y), Z(y)) = ι ex_{μ y} η(μ y)`. -/
theorem p1nnKE_act (q : ((ScBanach.const ℂ).prod EU) 0) {y : S2}
    (hy : p1nsHt (p1nnMuQ Qf q.1 y) ≤ p1nnH1) :
    p1nnKE (p1nnMuQ Qf q.1 y) (p1nnAq hA δ h0 hmono hD Qf q y)
        (p1nnZq hA δ h0 hmono hD Qf p1nnPhiB q y) =
      ((p1NLoc.ex ⟨p1nnMuQ Qf q.1 y,
        p1NEta hA δ h0 hmono hD q.2 (Sum.inl (p1nnMuQ Qf q.1 y))⟩ : S2) : E3) := by
  set y' := p1nnMuQ Qf q.1 y with hy'
  set η := p1NEta hA δ h0 hmono hD q.2 with hη
  set G : E3 := ((p1NLoc.ex ⟨y', η (Sum.inl y')⟩ : S2) : E3) with hG
  have h1 : p1nsHt y' ≤ 4 / 5 → p1lG (p1lCen (y' : E3)) y' (p1nnAq hA δ h0 hmono hD Qf q y) =
      G := fun h => by
    change p1lG (p1lCen (y' : E3)) y' (p1nsAf η y') = G
    rw [p1nsAf_far η h, hG, p1NLoc_ex_coe]
  have h2 : 1 / 2 ≤ p1nsHt y' →
      ((p1nnNk y' (p1nnZq hA δ h0 hmono hD Qf p1nnPhiB q y) : S2) : E3) = G := fun h => by
    have hZ := p1nnZq_far hA δ h0 hmono hD p1nnPhiB q (p1nnPhiB_eq_one hy) (by linarith)
    rw [hG, hZ]
    have hs : y' ∈ (φ₂).source := p1ns_mem_source (p1ns_ne_neg_of_ht (by linarith))
    rw [p1NLoc_chart hs (p1ns_cen_eq h)]
    rfl
  unfold p1nnKE
  by_cases hlo : p1nsHt y' ≤ 4 / 5
  · by_cases hhi : 1 / 2 ≤ p1nsHt y'
    · rw [h1 hlo, h2 hhi, ← add_smul, sub_add_cancel, one_smul]
    · rw [p1nsTht, p1nsCut_eq_zero (by norm_num) (not_le.1 hhi).le, h1 hlo]; simp
  · rw [p1nsTht, p1nsCut_eq_one (by norm_num) (not_le.1 hlo).le,
      h2 (by linarith [not_le.1 hlo])]
    simp

/-- **`|K| = 1` at the actual moved sections**, for every `y`. -/
theorem norm_p1nnKE_act (q : ((ScBanach.const ℂ).prod EU) 0) (y : S2) :
    ‖p1nnKE (p1nnMuQ Qf q.1 y) (p1nnAq hA δ h0 hmono hD Qf q y)
        (p1nnZq hA δ h0 hmono hD Qf p1nnPhiB q y)‖ = 1 := by
  by_cases hy : p1nsHt (p1nnMuQ Qf q.1 y) ≤ p1nnH1
  · rw [p1nnKE_act hA δ h0 hmono hD q hy]
    exact norm_eq_of_mem_sphere _
  · have hθ : p1nsTht (p1nnMuQ Qf q.1 y) = 1 :=
      p1nsCut_eq_one (by norm_num) (by linarith [not_le.1 hy, p1nn_four_fifths_lt_h1])
    rw [p1nnKE, hθ, sub_self, zero_smul, zero_add, one_smul]
    exact norm_eq_of_mem_sphere _

/-- **The section given by the output at the actual moved sections**: where the height of `μ y`
is `≤ h₁`, `ex_y⁻¹(g(N K)) = ex_y⁻¹(g(ex_{μ y} η(μ y)))`. -/
theorem p1nn_out_act (gf : S2 → S2) (q : ((ScBanach.const ℂ).prod EU) 0) {y : S2}
    (hy : p1nsHt (p1nnMuQ Qf q.1 y) ≤ p1nnH1) :
    p1NLocInv y (gf (retr (p1nnKE (p1nnMuQ Qf q.1 y) (p1nnAq hA δ h0 hmono hD Qf q y)
        (p1nnZq hA δ h0 hmono hD Qf p1nnPhiB q y)))) =
      p1NLocInv y (gf (p1NLoc.ex ⟨p1nnMuQ Qf q.1 y,
        p1NEta hA δ h0 hmono hD q.2 (Sum.inl (p1nnMuQ Qf q.1 y))⟩)) := by
  rw [p1nnKE_act hA δ h0 hmono hD q hy, retr_coe]

end Act

/-! ## 7. Witness -/

/-- **Witness**: `ρ = 0` is smooth and supported in `p1nnLamU Q_f` for every `Q_f`, and `g = id`
is smooth. -/
theorem p1nn_coef_witness (Qf : ℂ → S2) :
    ContDiff ℝ ∞ (0 : (Fin 2 → ℝ) → ℝ) ∧ tsupport (0 : (Fin 2 → ℝ) → ℝ) ⊆ p1nnLamU Qf ∧
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (id : S2 → S2) := by
  refine ⟨contDiff_const, ?_, contMDiff_id⟩
  rw [tsupport, Function.support_zero, closure_empty]
  exact empty_subset _

end GWMemoir
