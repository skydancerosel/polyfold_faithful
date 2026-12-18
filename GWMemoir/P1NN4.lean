import GWMemoir.P1NN3
import GWMemoir.P1MobCompMRd
import GWMemoir.P1NZeroPos

/-!
# Two ghost-bubble charts of one stratum: the moved stabilization point over `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (the implicit
function `λ(a, η)` of the transitions between charts of the same type), for the ghost-bubble
charts `N_s(c)` of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (`GWMemoir.P1NP312Unif`).

By `GWMemoir.p1nn_tau_zero_spec`, the transition `N_s(c) → N_s(c')` over `a = 0` moves the
stabilization point `σ = e₁` of the main sphere to a point `q₀` with `u_x(q₀) = c'₁`,
`u_x = M_c ∘ exp_{u₀}(η_x)`.  Here this equation is solved near a point `y* = ψ_z⁻¹ κ₀` of the
core of a disc `i` of the atlas on the main sphere (`A.center i = inl z`, `ψ_z` the chart of
`S²` at `z`), for every `x ∈ E_{u₀}` of small norm, with the target read in the chart `ψ_t` at
`t = M_c(y*)`: for `π` near `ψ_t(t)` the equation `ψ_t(u_x(ψ_z⁻¹(κ₀ + λ))) = π` has exactly one
solution `λ = g(π, x)` in a closed ball, and `g` is continuous and sc-smooth on
`E² ⊕ E_{u₀}`.

## The equation

* `p1nnQ i κ`: the strip coordinates of the chart point `κ` in the disc `i`;
  `p1nnPt i (p1nnQ i κ) = inl (ψ_z⁻¹ κ)` (`p1nn_pt_q`).
* `p1nnPhi z c t κ₀ (π, λ, w) = ψ_t(M_c(ex(ψ_z⁻¹(κ₀ + λ), Γ w))) − π` with `Γ = Γ_{z → ψ_z⁻¹(κ₀+λ)}`;
  **`contDiffOn_p1nnPhi`**: `C^∞` on the open set `p1nnW` where the value lies in the chart at
  `t`.
* **`p1nn_Fq_eq`**: with the moving evaluation `p1nnRd` of `GWMemoir.P1NN2`,
  `Φ(π, λ, Rd(λ, x)) = ψ_t(u_x(inl(ψ_z⁻¹(κ₀ + λ)))) − π` for every `λ`.

## The solution

* `p1nn_fix`: a map of a closed ball of a complete normed space into itself with Lipschitz
  constant `1/2` has a fixed point there.
* **`p1nn_q0`**: if `placeInv κ₀` lies in the core of the disc and `ψ_z⁻¹ κ₀` outside the neck
  region `p1nzpN A` of the main sphere, there are `r, s, ρ > 0` and `g` such that on
  `O = {(π, x) | ‖π − ψ_t(t)‖ < s, ‖x‖ < r}`: `‖g‖ ≤ ρ`, `u_x(ψ_z⁻¹(κ₀ + g))` lies in the
  chart at `t` and is read `π` there, every `λ` with `‖λ‖ ≤ ρ` solving the equation is `g`,
  `g` is continuous on `O` and sc-smooth on `O`.  The proof is a contraction
  `λ ↦ λ − B(ψ_t u_x ψ_z⁻¹(κ₀ + λ) − π)`, `B` the inverse of the derivative of
  `ψ_t M_c ψ_z⁻¹` at `κ₀`, from the `C¹`-closeness of `u_x` to `M_c` on the disc cores
  (`p1nn_close`, from `GWMemoir.p1nzp_exists_close`); the sc-smoothness is
  `GWMemoir.p1nn_sharp_isScSmooth`.
* **`p1nn_q0_near`**: for `‖x‖` small every point `y` of the main sphere with `u_x(inl y) = t`
  lies within `ρ` of `y*` in the chart at `z` (`C⁰`-closeness on the disc cores in the charts
  at `t` and `−t`, and on the necks in the chart at `−t`).
* **`p1nn_q0_pt`**: `p1nn_q0` together with the uniqueness of the solution of `u_x(inl y) = t`
  on the whole main sphere for `π = ψ_t(t)` and `‖x‖` small.

## Witness

`p1nn_q0_hyp`: the hypotheses hold for a disc containing `−e₂` in its core, with `κ₀` the chart
point of `−e₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

/-! ## 1. A fixed point lemma -/

section Fix

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **A contraction of a closed ball has a fixed point in it.** -/
theorem p1nn_fix {T : F → F} {ρ : ℝ} (hρ : 0 ≤ ρ) (hm : ∀ l, ‖l‖ ≤ ρ → ‖T l‖ ≤ ρ)
    (hL : ∀ l m, ‖l‖ ≤ ρ → ‖m‖ ≤ ρ → ‖T l - T m‖ ≤ 1 / 2 * ‖l - m‖) :
    ∃ l, ‖l‖ ≤ ρ ∧ T l = l := by
  have : CompleteSpace (closedBall (0 : F) ρ) := isClosed_closedBall.completeSpace_coe
  have hmem : ∀ l : closedBall (0 : F) ρ, T l ∈ closedBall (0 : F) ρ := fun l =>
    mem_closedBall_zero_iff.2 (hm _ (mem_closedBall_zero_iff.1 l.2))
  have : Nonempty (closedBall (0 : F) ρ) := ⟨⟨0, mem_closedBall_self hρ⟩⟩
  set T' : closedBall (0 : F) ρ → closedBall (0 : F) ρ := fun l => ⟨T l, hmem l⟩ with hT'
  have hn : ∀ l : closedBall (0 : F) ρ, ‖(l : F)‖ ≤ ρ := fun l => mem_closedBall_zero_iff.1 l.2
  have hK : ContractingWith (1 / 2 : ℝ≥0) T' := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun l m => ?_
    change dist (T l) (T m) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (l : F) (m : F)
    rw [dist_eq_norm, dist_eq_norm]
    have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [this]
    exact hL _ _ (hn l) (hn m)
  have hfix := ContractingWith.fixedPoint_isFixedPt (f := T') hK
  exact ⟨_, hn _, congrArg Subtype.val hfix⟩

/-- **Uniqueness**: two fixed points in the ball coincide. -/
theorem p1nn_fix_unique {T : F → F} {ρ : ℝ}
    (hL : ∀ l m, ‖l‖ ≤ ρ → ‖m‖ ≤ ρ → ‖T l - T m‖ ≤ 1 / 2 * ‖l - m‖) {l m : F}
    (hl : ‖l‖ ≤ ρ) (hm : ‖m‖ ≤ ρ) (hTl : T l = l) (hTm : T m = m) : l = m := by
  have h := hL l m hl hm
  rw [hTl, hTm] at h
  have h0 : ‖l - m‖ = 0 := by linarith [norm_nonneg (l - m)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-- **Lipschitz dependence of the fixed point**: `‖l − m‖ ≤ 2 ‖T' m − T m‖` for a fixed point
`l` of `T'` and `m` of `T`, where `T'` has Lipschitz constant `1/2`. -/
theorem p1nn_fix_dist {T T' : F → F} {ρ : ℝ}
    (hL : ∀ l m, ‖l‖ ≤ ρ → ‖m‖ ≤ ρ → ‖T' l - T' m‖ ≤ 1 / 2 * ‖l - m‖) {l m : F}
    (hl : ‖l‖ ≤ ρ) (hm : ‖m‖ ≤ ρ) (hTl : T' l = l) (hTm : T m = m) :
    ‖l - m‖ ≤ 2 * ‖T' m - T m‖ := by
  have h1 := hL l m hl hm
  have h2 : l - m = (T' l - T' m) + (T' m - T m) := by rw [hTl, hTm]; abel
  have h3 : ‖l - m‖ ≤ ‖T' l - T' m‖ + ‖T' m - T m‖ := by
    rw [h2]; exact norm_add_le _ _
  linarith

end Fix

/-! ## 2. The equation in the coordinates of a disc -/

section Eq

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The strip coordinates of the chart point `κ`** in the disc `i`. -/
def p1nnQ (i : Fin A.nd) (κ : E2) : ℝ × ℝ := placeInv (X := twoSpheres) (A.center i) (A.ε i) κ

lemma contDiff_p1nnQ (i : Fin A.nd) : ContDiff ℝ ∞ (p1nnQ i) := by
  unfold p1nnQ placeInv
  have hp : ∀ j : Fin 2, ContDiff ℝ ∞ fun w : E2 => w j := fun j =>
    (EuclideanSpace.proj j : E2 →L[ℝ] ℝ).contDiff
  refine ContDiff.prodMk ?_ ?_
  · exact (hp 0).comp ((contDiff_id.sub contDiff_const).const_smul _)
  · exact ((hp 1).comp ((contDiff_id.sub contDiff_const).const_smul _)).add contDiff_const

lemma p1nn_pt_q {i : Fin A.nd} {z : S2} (hz : A.center i = Sum.inl z) (κ : E2) :
    p1nnPt i (p1nnQ i κ) = Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm κ) := by
  unfold p1nnPt p1nnQ NodalSurface.discPt
  rw [place_placeInv _ (A.ε_pos i).ne', hz]
  exact congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M' := S2) z) κ

/-- **The equation**: `Φ(π, λ, w) = ψ_t(M_c(ex(ψ_z⁻¹(κ₀ + λ), Γ_{z → ψ_z⁻¹(κ₀+λ)} w))) − π`. -/
def p1nnPhi (z : S2) (c : p1Conf3) (t : S2) (κ₀ : E2) (v : E2 × E2 × E2) : E2 :=
  extChartAt 𝓘(ℝ, E2) t (p1Mob c (retr (mmY1 z (κ₀ + v.2.1, v.2.2)))) - v.1

/-- Its domain: the value lies in the chart at `t`. -/
def p1nnW (z : S2) (c : p1Conf3) (t : S2) (κ₀ : E2) : Set (E2 × E2 × E2) :=
  {v | p1Mob c (retr (mmY1 z (κ₀ + v.2.1, v.2.2))) ∈ (extChartAt 𝓘(ℝ, E2) t).source}

lemma p1nn_contMDiffAt_G (z : S2) (c : p1Conf3) (κ₀ : E2) (v : E2 × E2 × E2) :
    ContMDiffAt 𝓘(ℝ, E2 × E2 × E2) 𝓘(ℝ, E2) ∞
      (fun v : E2 × E2 × E2 => p1Mob c (retr (mmY1 z (κ₀ + v.2.1, v.2.2)))) v := by
  have hl : ContDiff ℝ ∞ fun v : E2 × E2 × E2 => ((κ₀ + v.2.1, v.2.2) : E2 × E2) :=
    (contDiff_const.add (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  have h1 : ContDiffAt ℝ ∞ (fun v : E2 × E2 × E2 => mmY1 z (κ₀ + v.2.1, v.2.2)) v :=
    (contDiffAt_mmY1 z _).comp v hl.contDiffAt
  have hne : mmY1 z (κ₀ + v.2.1, v.2.2) ≠ 0 := by
    intro h
    have := norm_mmY1 z (κ₀ + v.2.1, v.2.2)
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have h2 : ContMDiffAt 𝓘(ℝ, E2 × E2 × E2) 𝓘(ℝ, E2) ∞
      (fun v : E2 × E2 × E2 => retr (mmY1 z (κ₀ + v.2.1, v.2.2))) v :=
    ContMDiffAt.comp (g := retr) v (ncM_contMDiffAt_retr hne) h1.contMDiffAt
  exact ((contMDiff_p1Mob_left c).contMDiffAt).comp v h2

lemma isOpen_p1nnW (z : S2) (c : p1Conf3) (t : S2) (κ₀ : E2) : IsOpen (p1nnW z c t κ₀) := by
  have hc : Continuous fun v : E2 × E2 × E2 => p1Mob c (retr (mmY1 z (κ₀ + v.2.1, v.2.2))) :=
    continuous_iff_continuousAt.2 fun v => (p1nn_contMDiffAt_G z c κ₀ v).continuousAt
  exact (isOpen_extChartAt_source t).preimage hc

/-- **The equation is `C^∞` on its domain.** -/
theorem contDiffOn_p1nnPhi (z : S2) (c : p1Conf3) (t : S2) (κ₀ : E2) :
    ContDiffOn ℝ ∞ (p1nnPhi z c t κ₀) (p1nnW z c t κ₀) := by
  intro v hv
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) t)
      (p1Mob c (retr (mmY1 z (κ₀ + v.2.1, v.2.2)))) :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact hv)
  have h2 := h1.comp v (p1nn_contMDiffAt_G z c κ₀ v)
  have h3 : ContDiffAt ℝ ∞ (fun v : E2 × E2 × E2 =>
      extChartAt 𝓘(ℝ, E2) t (p1Mob c (retr (mmY1 z (κ₀ + v.2.1, v.2.2))))) v :=
    contMDiffAt_iff_contDiffAt.1 h2
  exact (h3.sub contDiffAt_fst).contDiffWithinAt

/-- The point `ex(ψ_z⁻¹ κ, Γ_{z → q}(Γ_{q → z} v)) = ex(q, v)`, `q = ψ_z⁻¹ κ`. -/
lemma p1nn_retr_mmY1 (z : S2) (κ v : E2) :
    retr (mmY1 z (κ, tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm κ) z
        ((extChartAt 𝓘(ℝ, E2) z).symm κ) v)) =
      p1NLoc.ex ⟨(extChartAt 𝓘(ℝ, E2) z).symm κ, v⟩ := by
  rw [mmY1_eq, retr_coe]
  congr 2
  exact s2_tcc_inv z _ (s2_symm_mem_source z κ) v

/-- **The value on the sections**: `M_c(ex(ψ_z⁻¹(κ₀ + λ), Γ Rd(λ, x))) = u_x(inl(ψ_z⁻¹(κ₀ + λ)))`. -/
theorem p1nn_G_eq {i : Fin A.nd} {z : S2} (hz : A.center i = Sum.inl z) (c : p1Conf3)
    (κ₀ : E2) (x : (p1NEuSc hA δ h0 hmono hD) 0) (l : E2) :
    p1Mob c (retr (mmY1 z (κ₀ + l, p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀ (l, x)))) =
      p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + l))) := by
  unfold p1nnRd
  dsimp only
  rw [p1nn_pt_q hz, hz]
  simp only [p1NFold_inl]
  rw [p1nn_retr_mmY1]
  rfl

/-- **The equation on the sections**: `Φ(π, λ, Rd(λ, x)) = ψ_t(u_x(inl(ψ_z⁻¹(κ₀ + λ)))) − π`
for every `λ`. -/
theorem p1nn_Fq_eq {i : Fin A.nd} {z : S2} (hz : A.center i = Sum.inl z) (c : p1Conf3) (t : S2)
    (κ₀ : E2) (π : E2) (x : (p1NEuSc hA δ h0 hmono hD) 0) (l : E2) :
    p1nsiFq (P := E2) (p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀) (p1nnPhi z c t κ₀) ((π, x), l) =
      extChartAt 𝓘(ℝ, E2) t
        (p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + l)))) - π := by
  change extChartAt 𝓘(ℝ, E2) t (p1Mob c (retr (mmY1 z
    (κ₀ + l, p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀ (l, x))))) - π = _
  rw [p1nn_G_eq hA δ h0 hmono hD hz]

/-- **The domain of the equation on the sections**: `((π, x), λ)` lies in it iff
`κ₀ + λ ∈ Λ₀` and `u_x(inl(ψ_z⁻¹(κ₀ + λ)))` lies in the chart at `t`. -/
theorem p1nn_mem_Uq {i : Fin A.nd} {z : S2} (hz : A.center i = Sum.inl z) (c : p1Conf3)
    (t : S2) (κ₀ : E2) (Λ₀ : Set E2) (π : E2) (x : (p1NEuSc hA δ h0 hmono hD) 0) (l : E2) :
    ((π, x), l) ∈ p1nsiUq (P := E2) (p1emV Λ₀ κ₀) (p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀)
        (p1nnW z c t κ₀) ↔
      κ₀ + l ∈ Λ₀ ∧ p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + l))) ∈
        (extChartAt 𝓘(ℝ, E2) t).source := by
  change κ₀ + l ∈ Λ₀ ∧ p1Mob c (retr (mmY1 z
    (κ₀ + l, p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀ (l, x)))) ∈
      (extChartAt 𝓘(ℝ, E2) t).source ↔ _
  rw [p1nn_G_eq hA δ h0 hmono hD hz]

end Eq

/-! ## 3. The readings of `M_c` and of `u_x` -/

section Read

/-- The reading `ψ_t ∘ M_c ∘ ψ_z⁻¹` of the centre on the main sphere. -/
def p1nnV0 (z : S2) (c : p1Conf3) (t : S2) (X : E2) : E2 :=
  extChartAt 𝓘(ℝ, E2) t (p1Mob c ((extChartAt 𝓘(ℝ, E2) z).symm X))

/-- The image `t = M_c(ψ_z⁻¹ κ₀)` of the base point. -/
def p1nnT (z : S2) (c : p1Conf3) (κ₀ : E2) : S2 := p1Mob c ((extChartAt 𝓘(ℝ, E2) z).symm κ₀)

lemma p1nn_continuous_M (z : S2) (c : p1Conf3) :
    Continuous fun X : E2 => p1Mob c ((extChartAt 𝓘(ℝ, E2) z).symm X) := by
  refine (contMDiff_p1Mob_left c).continuous.comp ?_
  refine continuous_iff_continuousAt.2 fun X => ?_
  exact ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
    ((isOpen_extChartAt_target z).mem_nhds (s2_mem_target z X))).continuousAt

lemma p1nn_V0_contDiffAt (z : S2) (c : p1Conf3) (t : S2) {X : E2}
    (hX : p1Mob c ((extChartAt 𝓘(ℝ, E2) z).symm X) ∈ (extChartAt 𝓘(ℝ, E2) t).source) :
    ContDiffAt ℝ ∞ (p1nnV0 z c t) X := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z).symm X :=
    (contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds (s2_mem_target z X))
  have h2 := ((contMDiff_p1Mob_left c).contMDiffAt).comp X h1
  have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) t)
      (p1Mob c ((extChartAt 𝓘(ℝ, E2) z).symm X)) :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact hX)
  exact contMDiffAt_iff_contDiffAt.1 (h3.comp X h2)

/-- **The derivative of `ψ_t ∘ M_c ∘ ψ_z⁻¹` at `κ₀` is injective** (`t = M_c(ψ_z⁻¹ κ₀)`): the
map has the left inverse `ψ_z ∘ M_c⁻¹ ∘ ψ_t⁻¹` near `κ₀`. -/
theorem p1nn_V0_inj (z : S2) (c : p1Conf3) (κ₀ : E2) :
    Injective (fderiv ℝ (p1nnV0 z c (p1nnT z c κ₀)) κ₀) := by
  set t := p1nnT z c κ₀ with ht
  have hts : t ∈ (extChartAt 𝓘(ℝ, E2) t).source := mem_extChartAt_source t
  have hV := p1nn_V0_contDiffAt z c t (X := κ₀) hts
  set W₀ : E2 → E2 := fun Y => extChartAt 𝓘(ℝ, E2) z
    (p1MobInv c ((extChartAt 𝓘(ℝ, E2) t).symm Y)) with hW₀
  have hy : p1MobInv c ((extChartAt 𝓘(ℝ, E2) t).symm (extChartAt 𝓘(ℝ, E2) t t)) ∈
      (extChartAt 𝓘(ℝ, E2) z).source := by
    rw [(extChartAt 𝓘(ℝ, E2) t).left_inv hts, ht, p1nnT, p1MobInv_p1Mob]
    exact s2_symm_mem_source z κ₀
  have hW : ContDiffAt ℝ ∞ W₀ (extChartAt 𝓘(ℝ, E2) t t) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) t).symm
        (extChartAt 𝓘(ℝ, E2) t t) :=
      (contMDiffOn_extChartAt_symm (n := ∞) t).contMDiffAt
        ((isOpen_extChartAt_target t).mem_nhds (s2_mem_target t _))
    have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
        (fun Y => p1MobInv c ((extChartAt 𝓘(ℝ, E2) t).symm Y)) (extChartAt 𝓘(ℝ, E2) t t) :=
      ContMDiffAt.comp (g := p1MobInv c) (extChartAt 𝓘(ℝ, E2) t t)
        ((contMDiff_p1MobInv_left c).contMDiffAt) h1
    have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z)
        (p1MobInv c ((extChartAt 𝓘(ℝ, E2) t).symm (extChartAt 𝓘(ℝ, E2) t t))) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact hy)
    exact contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E2) z) (extChartAt 𝓘(ℝ, E2) t t) h3 h2)
  have hev : W₀ ∘ p1nnV0 z c t =ᶠ[𝓝 κ₀] id := by
    filter_upwards [(p1nn_continuous_M z c).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source t).mem_nhds hts)] with X hX
    simp only [comp_apply, p1nnV0, hW₀, id]
    rw [(extChartAt 𝓘(ℝ, E2) t).left_inv hX, p1MobInv_p1Mob,
      (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z X)]
  have hVt : p1nnV0 z c t κ₀ = extChartAt 𝓘(ℝ, E2) t t := rfl
  have hd : HasFDerivAt (W₀ ∘ p1nnV0 z c t)
      ((fderiv ℝ W₀ (p1nnV0 z c t κ₀)).comp (fderiv ℝ (p1nnV0 z c t) κ₀)) κ₀ := by
    rw [hVt]
    have hWd := (hW.differentiableAt (by simp)).hasFDerivAt
    rw [← hVt] at hWd ⊢
    exact hWd.comp κ₀ (hV.differentiableAt (by simp)).hasFDerivAt
  have hid := (hd.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id κ₀)
  intro v w hvw
  have e1 := congrArg (fun T : E2 →L[ℝ] E2 => T v) hid
  have e2 := congrArg (fun T : E2 →L[ℝ] E2 => T w) hid
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
  rw [← e1, ← e2, hvw]

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}

/-- The reading `ψ_t ∘ u_x ∘ ψ_z⁻¹` of the map of `x` on the main sphere. -/
def p1nnF (z : S2) (c : p1Conf3) (t : S2) (x : (p1NEuSc hA δ h0 hmono hD) 0) (X : E2) : E2 :=
  extChartAt 𝓘(ℝ, E2) t (p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X)))

lemma p1nn_areaPt {i : Fin A.nd} {z : S2} (hz : A.center i = Sum.inl z) (X : E2) :
    twoSpheres.areaPt (A.center i) X = Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X) := by
  unfold NodalSurface.areaPt
  rw [hz]
  exact congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M' := S2) z) X

lemma p1nn_chart_discPt (i : Fin A.nd) (X : E2) :
    extChartAt 𝓘(ℝ, E2) (A.center i) (twoSpheres.discPt (A.center i) (A.ε i) (p1nnQ i X)) = X := by
  unfold NodalSurface.discPt p1nnQ
  rw [place_placeInv _ (A.ε_pos i).ne']
  exact (extChartAt 𝓘(ℝ, E2) (A.center i)).right_inv (by rw [twoSpheres_target]; exact mem_univ X)

lemma p1nn_coord_le (w : E2) (j : Fin 2) : |w j| ≤ ‖w‖ := by
  have := PiLp.norm_apply_le w j
  rwa [Real.norm_eq_abs] at this

lemma p1nnQ_sub (i : Fin A.nd) (X κ₀ : E2) :
    (p1nnQ i X).1 = (p1nnQ i κ₀).1 + (A.ε i)⁻¹ * (X - κ₀) 0 ∧
      (p1nnQ i X).2 = (p1nnQ i κ₀).2 + (A.ε i)⁻¹ * (X - κ₀) 1 := by
  simp only [p1nnQ, placeInv, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  constructor <;> ring

variable (hA δ h0 hmono hD) in
/-- **`C¹`-closeness of `u_x` to `M_c` near `ψ_z⁻¹ κ₀`**: if the closed ball of radius `ρ` about
`κ₀` is mapped by `ψ_z⁻¹` outside the neck region `p1nzpN A` of the main sphere and by
`M_c ∘ ψ_z⁻¹` into the chart at `t`, then for `ε > 0` there is `r > 0` such that for `‖x‖ < r`
and `‖X − κ₀‖ ≤ ρ`: `u_x(inl(ψ_z⁻¹ X))` lies in the chart at `t`, `‖F_x(X) − V₀(X)‖ < ε`, `F_x`
is differentiable at `X` and `‖DF_x(X) − DV₀(X)‖ < ε`, with `F_x = ψ_t ∘ u_x ∘ ψ_z⁻¹`,
`V₀ = ψ_t ∘ M_c ∘ ψ_z⁻¹`.  The points of the ball lie in disc cores (`p1nzp_cover`). -/
theorem p1nn_close (z : S2) (c : p1Conf3) (t : S2) (κ₀ : E2) {ρ : ℝ}
    (hN : ∀ X, ‖X - κ₀‖ ≤ ρ → (extChartAt 𝓘(ℝ, E2) z).symm X ∉ p1nzpN A)
    (hS : ∀ X, ‖X - κ₀‖ ≤ ρ →
      p1Mob c ((extChartAt 𝓘(ℝ, E2) z).symm X) ∈ (extChartAt 𝓘(ℝ, E2) t).source)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ X, ‖X - κ₀‖ ≤ ρ →
      p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X)) ∈
          (extChartAt 𝓘(ℝ, E2) t).source ∧
        ‖p1nnF z c t x X - p1nnV0 z c t X‖ < ε ∧
        DifferentiableAt ℝ (p1nnF z c t x) X ∧
        ‖fderiv ℝ (p1nnF z c t x) X - fderiv ℝ (p1nnV0 z c t) X‖ < ε := by
  set ψz := extChartAt 𝓘(ℝ, E2) z with hψz
  have hcz : Continuous ψz.symm := continuous_iff_continuousAt.2 fun X =>
    ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds (s2_mem_target z X))).continuousAt
  set Kc : Set twoSpheres.S := Sum.inl '' (ψz.symm '' closedBall κ₀ ρ) with hKcdef
  have hKc : IsClosed Kc :=
    (((isCompact_closedBall κ₀ ρ).image hcz).image continuous_inl).isClosed
  have hKi : Kc ⊆ (extChartAt 𝓘(ℝ, E2) (Sum.inl z : twoSpheres.S)).source := by
    rintro _ ⟨_, ⟨X, -, rfl⟩, rfl⟩
    exact p1nzp_inl_mem_source (s2_symm_mem_source z X)
  have hKq : ∀ y ∈ Kc, p1Mob c (p1NFold y) ∈ (extChartAt 𝓘(ℝ, E2) t).source := by
    rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact hS X (by rwa [mem_closedBall, dist_eq_norm] at hX)
  obtain ⟨r, hr, H⟩ := p1nzp_exists_close hA δ h0 hmono p1NLoc (contMDiff_p1Mob_left c)
    (Sum.inl z) t hKc hKi hKq hε
  refine ⟨r, hr, fun x hx X hX => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  obtain ⟨k, p, hp, hkp⟩ := p1nzp_cover hA (hN X hX)
  have hyK : twoSpheres.discPt (A.center k) (A.ε k) p ∈ Kc := by
    rw [← hkp]
    exact ⟨_, ⟨X, by rwa [mem_closedBall, dist_eq_norm], rfl⟩, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := H _ x.1 hc hrep hx k p hp hyK
  rw [← hkp] at h1 h2 h3 h4
  have ef : ((fun y => extChartAt 𝓘(ℝ, E2) t (p1Mob c (p1NPre p1NLoc
      (p1NEta hA δ h0 hmono hD x) y))) ∘ twoSpheres.areaPt (Sum.inl z)) = p1nnF z c t x := by
    funext X'
    change extChartAt 𝓘(ℝ, E2) t (p1Mob c (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)
      ((extChartAt 𝓘(ℝ, E2) (Sum.inl z : twoSpheres.S)).symm X'))) = _
    rw [extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M' := S2) z]
    rfl
  have e0 : ((fun y => extChartAt 𝓘(ℝ, E2) t (p1Mob c (p1NFold y))) ∘
      twoSpheres.areaPt (Sum.inl z)) = p1nnV0 z c t := by
    funext X'
    change extChartAt 𝓘(ℝ, E2) t (p1Mob c (p1NFold
      ((extChartAt 𝓘(ℝ, E2) (Sum.inl z : twoSpheres.S)).symm X'))) = _
    rw [extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M' := S2) z]
    rfl
  have ept : extChartAt 𝓘(ℝ, E2) (Sum.inl z : twoSpheres.S) (Sum.inl (ψz.symm X)) = X := by
    rw [extChartAt_inl_apply]
    exact ψz.right_inv (s2_mem_target z X)
  rw [ef] at h3
  rw [ef, e0] at h4
  refine ⟨h1, h2, ?_, ?_⟩
  · convert h3 using 1
    exact ept.symm
  · convert h4 using 4 <;> exact ept.symm

end Read

/-! ## 4. The solutions of `u_x(y) = t` lie near `ψ_z⁻¹ κ₀` -/

section Near

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- The chart of `S²` at `w` is `S² ∖ {−w}`. -/
lemma p1nn_s2_source {w y : S2} : y ∈ (extChartAt 𝓘(ℝ, E2) w).source ↔ y ≠ -w := by
  rw [extChartAt_source]
  have h : (chartAt E2 w).source = {-w}ᶜ := stereographic'_source (n := 2) (-w)
  rw [h]
  rfl

/-- Every point of `S²` lies within `3/2` of `w` or of `−w`. -/
lemma p1nn_s2_cover (w y : S2) : dist y w ≤ 3 / 2 ∨ dist y (-w) ≤ 3 / 2 := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  have hy : ‖(y : E3)‖ = 1 := norm_eq_of_mem_sphere y
  have hw : ‖(w : E3)‖ = 1 := norm_eq_of_mem_sphere w
  have e1 : dist y w = ‖(y : E3) - w‖ := by rw [Subtype.dist_eq, dist_eq_norm]
  have e2 : dist y (-w) = ‖(y : E3) + w‖ := by
    rw [Subtype.dist_eq, dist_eq_norm, coe_neg_sphere, sub_neg_eq_add]
  have par : ‖(y : E3) - w‖ ^ 2 + ‖(y : E3) + w‖ ^ 2 = 4 := by
    rw [norm_sub_sq_real, norm_add_sq_real, hy, hw]; ring
  rw [e1] at h1
  rw [e2] at h2
  nlinarith [norm_nonneg ((y : E3) - w), norm_nonneg ((y : E3) + w)]

lemma p1nn_continuous_symm (z : S2) : Continuous (extChartAt 𝓘(ℝ, E2) z).symm :=
  continuous_iff_continuousAt.2 fun X =>
    ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds (s2_mem_target z X))).continuousAt

/-- **The solutions of `u_x(y) = t` lie near `y* = ψ_z⁻¹ κ₀`** (`t = M_c(y*)`): if `y*` lies
outside the neck region `p1nzpN A`, then for `ρ > 0` there is `r > 0` such that for `‖x‖ < r`
every point `y` of the main sphere with `u_x(inl y) = t` lies in the chart at `z` with
`‖ψ_z(y) − κ₀‖ < ρ`.  On the disc cores `u_x` is `C⁰`-close to `M_c` in the charts at `t` and
at `−t`; on the necks and at the nodal points `u_x` stays in the chart at `−t`, which omits
`t`. -/
theorem p1nn_q0_near (z : S2) (c : p1Conf3) (κ₀ : E2)
    (hN : (extChartAt 𝓘(ℝ, E2) z).symm κ₀ ∉ p1nzpN A) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ y : S2,
      p1nnU0 c x (Sum.inl y) = p1nnT z c κ₀ →
        y ∈ (extChartAt 𝓘(ℝ, E2) z).source ∧ ‖extChartAt 𝓘(ℝ, E2) z y - κ₀‖ < ρ := by
  set t := p1nnT z c κ₀ with ht
  set ys := (extChartAt 𝓘(ℝ, E2) z).symm κ₀ with hys
  have hts : t ∈ (extChartAt 𝓘(ℝ, E2) t).source := mem_extChartAt_source t
  have hzs : ys ∈ (extChartAt 𝓘(ℝ, E2) z).source := s2_symm_mem_source z κ₀
  set R : E2 → S2 := fun Y => p1MobInv c ((extChartAt 𝓘(ℝ, E2) t).symm Y) with hR
  have hRc : Continuous R := (contMDiff_p1MobInv_left c).continuous.comp (p1nn_continuous_symm t)
  have hR0 : R (extChartAt 𝓘(ℝ, E2) t t) = ys := by
    change p1MobInv c ((extChartAt 𝓘(ℝ, E2) t).symm (extChartAt 𝓘(ℝ, E2) t t)) = ys
    rw [(extChartAt 𝓘(ℝ, E2) t).left_inv hts, ht, p1nnT, p1MobInv_p1Mob]
  have hev : ∀ᶠ Y in 𝓝 (extChartAt 𝓘(ℝ, E2) t t), R Y ∈ (extChartAt 𝓘(ℝ, E2) z).source ∧
      ‖extChartAt 𝓘(ℝ, E2) z (R Y) - κ₀‖ < ρ := by
    have h1 : ∀ᶠ Y in 𝓝 (extChartAt 𝓘(ℝ, E2) t t), R Y ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
      hRc.continuousAt.preimage_mem_nhds (by rw [hR0]; exact (isOpen_extChartAt_source z).mem_nhds hzs)
    have h2 : ContinuousAt (fun Y => extChartAt 𝓘(ℝ, E2) z (R Y)) (extChartAt 𝓘(ℝ, E2) t t) :=
      ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E2) z) (continuousAt_extChartAt' (by rw [hR0]; exact hzs))
        hRc.continuousAt
    have hv : extChartAt 𝓘(ℝ, E2) z (R (extChartAt 𝓘(ℝ, E2) t t)) = κ₀ := by
      rw [hR0, hys]; exact (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z κ₀)
    have h3 := h2.eventually (Metric.ball_mem_nhds _ hρ)
    filter_upwards [h1, h3] with Y hY1 hY2
    refine ⟨hY1, ?_⟩
    change dist _ _ < ρ at hY2
    rwa [hv, dist_eq_norm] at hY2
  obtain ⟨ε, hε, hεY⟩ := Metric.eventually_nhds_iff.1 hev
  -- the pieces of the disc cores
  set w : S2 := pt 0
  have hMc : Continuous (p1Mob c) := (contMDiff_p1Mob_left c).continuous
  have hcl : ∀ (w' : S2) (b : Bool), IsClosed (Sum.inl '' ({y : S2 | dist y w' ≤ 3 / 2} ∩
      {y | cond b (1 ≤ dist (p1Mob c y) (-t)) (dist (p1Mob c y) (-t) ≤ 1)}) :
      Set twoSpheres.S) := by
    intro w' b
    refine isClosedMap_inl _ ((isClosed_le (continuous_id.dist continuous_const)
      continuous_const).inter ?_)
    cases b
    · exact isClosed_le (hMc.dist continuous_const) continuous_const
    · exact isClosed_le continuous_const (hMc.dist continuous_const)
  have hci : ∀ (w' : S2) (b : Bool), (Sum.inl '' ({y : S2 | dist y w' ≤ 3 / 2} ∩
      {y | cond b (1 ≤ dist (p1Mob c y) (-t)) (dist (p1Mob c y) (-t) ≤ 1)}) :
      Set twoSpheres.S) ⊆ (extChartAt 𝓘(ℝ, E2) (Sum.inl w' : twoSpheres.S)).source := by
    rintro w' b _ ⟨y, ⟨hy, -⟩, rfl⟩
    refine p1nzp_inl_mem_source (p1nn_s2_source.2 fun e => ?_)
    have h2 : dist y w' = 2 := by
      rw [e, Subtype.dist_eq, dist_eq_norm, coe_neg_sphere, ← neg_add', norm_neg, ← two_smul ℝ,
        norm_smul, norm_eq_of_mem_sphere w']
      norm_num
    change dist y w' ≤ 3 / 2 at hy
    linarith
  have htt : dist (t : S2) (-t) = 2 := by
    rw [Subtype.dist_eq, dist_eq_norm, coe_neg_sphere, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
      norm_eq_of_mem_sphere t]
    norm_num
  have hcq : ∀ (w' : S2) (b : Bool), ∀ y ∈ (Sum.inl '' ({y : S2 | dist y w' ≤ 3 / 2} ∩
      {y | cond b (1 ≤ dist (p1Mob c y) (-t)) (dist (p1Mob c y) (-t) ≤ 1)}) :
      Set twoSpheres.S), p1Mob c (p1NFold y) ∈
        (extChartAt 𝓘(ℝ, E2) (cond b t (-t))).source := by
    rintro w' b _ ⟨y, ⟨-, hb⟩, rfl⟩
    rw [p1NFold_inl]
    cases b
    · refine p1nn_s2_source.2 fun e => ?_
      change dist (p1Mob c y) (-t) ≤ 1 at hb
      simp only [cond_false, neg_neg] at e
      rw [e] at hb
      linarith
    · refine p1nn_s2_source.2 fun e => ?_
      change 1 ≤ dist (p1Mob c y) (-t) at hb
      simp only [cond_true] at e
      rw [e, dist_self] at hb
      linarith
  have hK : ∀ (w' : S2) (b : Bool), ∃ r > 0, ∀ (η : Section E2 twoSpheres)
      (v : (blocks A δ h0 hmono) 0), IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ (k : Fin A.nd) (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        twoSpheres.discPt (A.center k) (A.ε k) p ∈ (Sum.inl '' ({y : S2 | dist y w' ≤ 3 / 2} ∩
          {y | cond b (1 ≤ dist (p1Mob c y) (-t)) (dist (p1Mob c y) (-t) ≤ 1)}) :
          Set twoSpheres.S) →
        p1Mob c (p1NPre p1NLoc η (twoSpheres.discPt (A.center k) (A.ε k) p)) ∈
          (extChartAt 𝓘(ℝ, E2) (cond b t (-t))).source ∧
        ‖extChartAt 𝓘(ℝ, E2) (cond b t (-t))
            (p1Mob c (p1NPre p1NLoc η (twoSpheres.discPt (A.center k) (A.ε k) p))) -
          extChartAt 𝓘(ℝ, E2) (cond b t (-t))
            (p1Mob c (p1NFold (twoSpheres.discPt (A.center k) (A.ε k) p)))‖ < ε := by
    intro w' b
    obtain ⟨r, hr, H⟩ := p1nzp_exists_close hA δ h0 hmono p1NLoc (contMDiff_p1Mob_left c)
      (Sum.inl w') (cond b t (-t)) (hcl w' b) (hci w' b) (hcq w' b) hε
    exact ⟨r, hr, fun η v hc hrep hv k p hp hy =>
      let h := H η v hc hrep hv k p hp hy; ⟨h.1, h.2.1⟩⟩
  choose rK hrK HK using hK
  -- the necks
  have hneN : ∀ y' ∈ p1nzpN A, p1Mob c y' ∈ (extChartAt 𝓘(ℝ, E2) (-t)).source := by
    intro y' hy'
    refine p1nn_s2_source.2 fun e => ?_
    rw [neg_neg, ht, p1nnT] at e
    have := p1Mob_injective c e
    rw [this] at hy'
    exact hN hy'
  have hJ : ∀ j : Fin A.nn, ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ y : twoSpheres.S,
        (y = A.node j ∨ ∃ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 ∧ y = twoSpheres.polar (A.hol j) p) →
        p1Mob c (p1NLoc.ex ⟨p1NFold y, η y⟩) ∈ (extChartAt 𝓘(ℝ, E2) (-t)).source := by
    intro j
    have hq0 : p1Mob c (p1NFold ((p1NAtlas A hA).node j)) ∈
        (extChartAt 𝓘(ℝ, E2) (-t)).source := by
      change p1Mob c (p1NFold (A.node j)) ∈ _
      rw [p1NFold_node (A := A) j]
      exact hneN _ (p1nzp_pt2_mem A)
    have hq : ∀ p : ℝ × ℝ, (p1NAtlas A hA).s0 j + 1 ≤ p.1 →
        p1Mob c (p1NFold (twoSpheres.polar ((p1NAtlas A hA).hol j) p)) ∈
          (extChartAt 𝓘(ℝ, E2) (-t)).source := by
      intro p hp
      change p1Mob c (p1NFold (twoSpheres.polar (A.hol j) p)) ∈ _
      rcases A.node_cases j with hj | hj
      · obtain ⟨y', hy', e⟩ := p1nzp_neck_mem hA j hj hp
        rw [e, p1NFold_inl]
        exact hneN _ hy'
      · have e : twoSpheres.polar (A.hol j) p =
            Sum.inr ((holChart (-1) (by norm_num)).symm (expPolar p)) := by
          rw [hA j, hj]; exact polar_nodeChart_inr p
        rw [e, p1NFold_inr]
        exact hneN _ (p1nzp_pt2_mem A)
    obtain ⟨r, hr, H⟩ := p1nz_exists_close_neck (A := p1NAtlas A hA) p1NLoc contMDiff_p1NFold
      δ h0 hmono (contMDiff_p1Mob_left c) j (-t) hq0 hq
    exact ⟨r, hr, fun η v hc hrep hv y hy => (H η v hc hrep hv y hy).1⟩
  choose rJ hrJ HJ using hJ
  -- the radius
  set rr : Bool × Bool ⊕ Fin A.nn → ℝ := fun o => Sum.elim (fun b => rK (cond b.1 w (-w)) b.2) rJ o
    with hrr
  have hrr0 : ∀ o, 0 < rr o := by
    rintro (b | j)
    · exact hrK _ _
    · exact hrJ j
  obtain ⟨hpos, hle⟩ := p1nz_inv_sum rr hrr0
  refine ⟨_, hpos, fun x hx y hy => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  have hyt : p1Mob c (p1NLoc.ex ⟨p1NFold (Sum.inl y : twoSpheres.S),
      p1NEta hA δ h0 hmono hD x (Sum.inl y)⟩) = t := hy
  have hnot : t ∉ (extChartAt 𝓘(ℝ, E2) (-t)).source := fun h =>
    (p1nn_s2_source.1 h) (neg_neg t).symm
  rcases (p1NAtlas A hA).cover (Sum.inl y) with ⟨k, p, hp, hkp⟩ | ⟨j, hj | ⟨p, hp, hjp⟩⟩
  · -- a disc core
    have hcase : ∀ b₁ b₂ : Bool, dist y (cond b₁ w (-w)) ≤ 3 / 2 →
        cond b₂ (1 ≤ dist (p1Mob c y) (-t)) (dist (p1Mob c y) (-t) ≤ 1) →
        y ∈ (extChartAt 𝓘(ℝ, E2) z).source ∧ ‖extChartAt 𝓘(ℝ, E2) z y - κ₀‖ < ρ := by
      intro b₁ b₂ h1 h2
      have hmem : twoSpheres.discPt (A.center k) (A.ε k) p ∈ (Sum.inl ''
          ({y : S2 | dist y (cond b₁ w (-w)) ≤ 3 / 2} ∩ {y | cond b₂ (1 ≤ dist (p1Mob c y) (-t))
            (dist (p1Mob c y) (-t) ≤ 1)}) : Set twoSpheres.S) := by
        change twoSpheres.discPt ((p1NAtlas A hA).center k) ((p1NAtlas A hA).ε k) p ∈ _
        rw [← hkp]
        exact ⟨y, ⟨h1, h2⟩, rfl⟩
      obtain ⟨g1, g2⟩ := HK (cond b₁ w (-w)) b₂ _ x.1 hc hrep
        (hx.trans_le (hle (Sum.inl (b₁, b₂)))) k p hp hmem
      have e : twoSpheres.discPt (A.center k) (A.ε k) p = Sum.inl y := by
        change twoSpheres.discPt ((p1NAtlas A hA).center k) ((p1NAtlas A hA).ε k) p = _
        exact hkp.symm
      rw [e] at g1 g2
      change p1Mob c (p1NLoc.ex ⟨p1NFold (Sum.inl y : twoSpheres.S),
        p1NEta hA δ h0 hmono hD x (Sum.inl y)⟩) ∈ _ at g1
      change ‖extChartAt 𝓘(ℝ, E2) (cond b₂ t (-t)) (p1Mob c (p1NLoc.ex
        ⟨p1NFold (Sum.inl y : twoSpheres.S), p1NEta hA δ h0 hmono hD x (Sum.inl y)⟩)) - _‖ < ε
        at g2
      rw [hyt] at g1 g2
      cases b₂
      · exact absurd g1 hnot
      · change 1 ≤ dist (p1Mob c y) (-t) at h2
        have hMs : p1Mob c y ∈ (extChartAt 𝓘(ℝ, E2) t).source := p1nn_s2_source.2 fun e' => by
          rw [e', dist_self] at h2; linarith
        change ‖extChartAt 𝓘(ℝ, E2) t t - extChartAt 𝓘(ℝ, E2) t (p1Mob c (p1NFold
          (Sum.inl y : twoSpheres.S)))‖ < ε at g2
        rw [p1NFold_inl] at g2
        have hd : dist (extChartAt 𝓘(ℝ, E2) t (p1Mob c y)) (extChartAt 𝓘(ℝ, E2) t t) < ε := by
          rw [dist_eq_norm, norm_sub_rev]; exact g2
        have hRy : R (extChartAt 𝓘(ℝ, E2) t (p1Mob c y)) = y := by
          simp only [hR, (extChartAt 𝓘(ℝ, E2) t).left_inv hMs, p1MobInv_p1Mob]
        have := hεY hd
        rwa [hRy] at this
    rcases p1nn_s2_cover w y with h1 | h1
    · rcases le_total 1 (dist (p1Mob c y) (-t)) with h2 | h2
      · exact hcase true true h1 h2
      · exact hcase true false h1 h2
    · rcases le_total 1 (dist (p1Mob c y) (-t)) with h2 | h2
      · exact hcase false true h1 h2
      · exact hcase false false h1 h2
  · -- a nodal point
    have g := HJ j _ x.1 hc hrep (hx.trans_le (hle (Sum.inr j))) (A.node j) (Or.inl rfl)
    have e : A.node j = Sum.inl y := hj.symm
    rw [e, hyt] at g
    exact absurd g hnot
  · -- a neck
    have g := HJ j _ x.1 hc hrep (hx.trans_le (hle (Sum.inr j)))
      (twoSpheres.polar (A.hol j) p) (Or.inr ⟨p, hp, rfl⟩)
    have e : twoSpheres.polar (A.hol j) p = Sum.inl y := hjp.symm
    rw [e, hyt] at g
    exact absurd g hnot

end Near

/-! ## 5. The solution -/

section Sol

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- The parameter set `{(π, x) | ‖π − ψ_t(t)‖ < s, ‖x‖ < r}` of the solution, `t = M_c(ψ_z⁻¹ κ₀)`. -/
def p1nnO (z : S2) (c : p1Conf3) (κ₀ : E2) (r s : ℝ) :
    Set (((ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)) 0) :=
  {p | ‖(p.1 : E2) - extChartAt 𝓘(ℝ, E2) (p1nnT z c κ₀) (p1nnT z c κ₀)‖ < s ∧ ‖p.2‖ < r}

lemma isOpen_p1nnO (z : S2) (c : p1Conf3) (κ₀ : E2) (r s : ℝ) :
    IsOpen (p1nnO hA δ h0 hmono hD z c κ₀ r s) :=
  (isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

/-- **The moved stabilization point over `a = 0`** (Lemma 3.15): for a disc `i` on the main
sphere (`A.center i = inl z`) and a chart point `κ₀` with `placeInv κ₀` in the disc core and
`ψ_z⁻¹ κ₀` outside the neck region `p1nzpN A`, and `t = M_c(ψ_z⁻¹ κ₀)`, there are `r, s, ρ > 0` and `g` such
that for `(π, x)` in `O = p1nnO z c κ₀ r s`:

* `‖g(π, x)‖ ≤ ρ`, `u_x(inl(ψ_z⁻¹(κ₀ + g)))` lies in the chart at `t` and is read `π` there;
* every `λ` with `‖λ‖ ≤ ρ` and `ψ_t(u_x(inl(ψ_z⁻¹(κ₀ + λ)))) = π` is `g(π, x)`;
* `g` is continuous on `O` and sc-smooth on `O ⊆ ℝ² ⊕ E_{u₀}`. -/
theorem p1nn_q0 {i : Fin A.nd} {z : S2} (hz : A.center i = Sum.inl z) (c : p1Conf3) (κ₀ : E2)
    (hκ : (p1nnQ i κ₀).1 ^ 2 + ((p1nnQ i κ₀).2 - 1 / 2) ^ 2 ≤ 1 / 16)
    (hN : (extChartAt 𝓘(ℝ, E2) z).symm κ₀ ∉ p1nzpN A) :
    ∃ (r s ρ : ℝ) (g : ((ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)) 0 → E2),
      0 < r ∧ 0 < s ∧ 0 < ρ ∧
      (∀ p ∈ p1nnO hA δ h0 hmono hD z c κ₀ r s, ‖g p‖ ≤ ρ ∧
        p1nnU0 c p.2 (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + g p))) ∈
          (extChartAt 𝓘(ℝ, E2) (p1nnT z c κ₀)).source ∧
        p1nnF z c (p1nnT z c κ₀) p.2 (κ₀ + g p) = p.1) ∧
      (∀ p ∈ p1nnO hA δ h0 hmono hD z c κ₀ r s, ∀ l : E2, ‖l‖ ≤ ρ →
        p1nnF z c (p1nnT z c κ₀) p.2 (κ₀ + l) = p.1 → l = g p) ∧
      ContinuousOn g (p1nnO hA δ h0 hmono hD z c κ₀ r s) ∧
      IsScSmooth (F := ScBanach.const E2) (p1nnO hA δ h0 hmono hD z c κ₀ r s) g := by
  classical
  set t := p1nnT z c κ₀ with ht
  set A₀ := fderiv ℝ (p1nnV0 z c t) κ₀ with hA₀
  have hinj : Injective A₀ := p1nn_V0_inj z c κ₀
  set B := Ring.inverse A₀ with hB
  have hBA : ∀ v, B (A₀ v) = v := p1nsi_inverse_apply hinj
  set Mb := ‖B‖ + 1 with hMb
  have hMb0 : 0 < Mb := by positivity
  have hBM : ‖B‖ ≤ Mb := by linarith
  have hts : t ∈ (extChartAt 𝓘(ℝ, E2) t).source := mem_extChartAt_source t
  have hV : ContDiffAt ℝ ∞ (p1nnV0 z c t) κ₀ := p1nn_V0_contDiffAt z c t hts
  -- the radius
  have hE1 : ∀ᶠ X in 𝓝 κ₀, p1Mob c ((extChartAt 𝓘(ℝ, E2) z).symm X) ∈
      (extChartAt 𝓘(ℝ, E2) t).source :=
    (p1nn_continuous_M z c).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source t).mem_nhds hts)
  have hE2 : ∀ᶠ X in 𝓝 κ₀, ‖fderiv ℝ (p1nnV0 z c t) X - A₀‖ < 1 / (4 * Mb) := by
    have h := (hV.continuousAt_fderiv (by simp)).eventually
      (Metric.ball_mem_nhds A₀ (by positivity : (0 : ℝ) < 1 / (4 * Mb)))
    filter_upwards [h] with X hX
    simpa [dist_eq_norm] using hX
  have hE3 : ∀ᶠ X in 𝓝 κ₀, (extChartAt 𝓘(ℝ, E2) z).symm X ∉ p1nzpN A := by
    have hc : ContinuousAt (extChartAt 𝓘(ℝ, E2) z).symm κ₀ :=
      ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
        ((isOpen_extChartAt_target z).mem_nhds (s2_mem_target z κ₀))).continuousAt
    exact hc.preimage_mem_nhds ((p1nzp_isCompact_N A).isClosed.isOpen_compl.mem_nhds hN)
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := Metric.eventually_nhds_iff.1 (hE1.and (hE2.and hE3))
  have hε : 0 < A.ε i := A.ε_pos i
  set ρ := min (ρ₁ / 2) (A.ε i / 128) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρρ₁ : ρ < ρ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρε : ρ ≤ A.ε i / 128 := min_le_right _ _
  have hball : ∀ X, ‖X - κ₀‖ ≤ ρ → p1Mob c ((extChartAt 𝓘(ℝ, E2) z).symm X) ∈
      (extChartAt 𝓘(ℝ, E2) t).source ∧ (‖fderiv ℝ (p1nnV0 z c t) X - A₀‖ < 1 / (4 * Mb) ∧
        (extChartAt 𝓘(ℝ, E2) z).symm X ∉ p1nzpN A) :=
    fun X hX => hρ₁' (by rw [dist_eq_norm]; linarith)
  -- closeness
  set ε₁ := min ρ 1 / (4 * Mb) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁a : ε₁ ≤ ρ / (4 * Mb) := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hε₁b : ε₁ ≤ 1 / (4 * Mb) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  obtain ⟨r, hr, H⟩ := p1nn_close hA δ h0 hmono hD z c t κ₀ (fun X hX => (hball X hX).2.2)
    (fun X hX => (hball X hX).1) hε₁0
  set s := ρ / (4 * Mb) with hs
  have hs0 : 0 < s := by positivity
  set O := p1nnO hA δ h0 hmono hD z c κ₀ r s with hO
  -- the contraction
  set T : ((ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)) 0 → E2 → E2 :=
    fun p l => l - B (p1nnF z c t p.2 (κ₀ + l) - p.1) with hT
  have hDer : ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ l : E2, ‖l‖ ≤ ρ →
      HasFDerivAt (fun l => p1nnF z c t x (κ₀ + l)) (fderiv ℝ (p1nnF z c t x) (κ₀ + l)) l ∧
      ‖fderiv ℝ (p1nnF z c t x) (κ₀ + l) - A₀‖ ≤ 1 / (2 * Mb) := by
    intro x hx l hl
    have hX : ‖(κ₀ + l) - κ₀‖ ≤ ρ := by rwa [add_sub_cancel_left]
    obtain ⟨-, -, h3, h4⟩ := H x hx _ hX
    refine ⟨h3.hasFDerivAt.comp l ((hasFDerivAt_id l).const_add κ₀) |>.congr_fderiv
      (by ext v; simp), ?_⟩
    have h5 := (hball _ hX).2.1
    calc ‖fderiv ℝ (p1nnF z c t x) (κ₀ + l) - A₀‖
        ≤ ‖fderiv ℝ (p1nnF z c t x) (κ₀ + l) - fderiv ℝ (p1nnV0 z c t) (κ₀ + l)‖ +
          ‖fderiv ℝ (p1nnV0 z c t) (κ₀ + l) - A₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 / (4 * Mb) + 1 / (4 * Mb) := by linarith
      _ = 1 / (2 * Mb) := by field_simp; ring
  have hBsmall : ∀ D : E2 →L[ℝ] E2, ‖D - A₀‖ ≤ 1 / (2 * Mb) →
      ‖ContinuousLinearMap.id ℝ E2 - B.comp D‖ ≤ 1 / 2 := by
    intro D hD
    have e : ContinuousLinearMap.id ℝ E2 - B.comp D = B.comp (A₀ - D) := by
      ext v
      simp [hBA]
    rw [e]
    calc ‖B.comp (A₀ - D)‖ ≤ ‖B‖ * ‖A₀ - D‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Mb * (1 / (2 * Mb)) := by
          rw [norm_sub_rev] at hD
          exact mul_le_mul hBM hD (norm_nonneg _) hMb0.le
      _ = 1 / 2 := by field_simp
  have hLip : ∀ p : ((ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)) 0, ‖p.2‖ < r →
      ∀ l m : E2, ‖l‖ ≤ ρ → ‖m‖ ≤ ρ → ‖T p l - T p m‖ ≤ 1 / 2 * ‖l - m‖ := by
    intro p hp l m hl hm
    have hd : ∀ y ∈ closedBall (0 : E2) ρ, HasFDerivWithinAt (T p)
        (ContinuousLinearMap.id ℝ E2 - B.comp (fderiv ℝ (p1nnF z c t p.2) (κ₀ + y)))
        (closedBall (0 : E2) ρ) y := by
      intro y hy
      have hy' : ‖y‖ ≤ ρ := mem_closedBall_zero_iff.1 hy
      have h1 := (hDer p.2 hp y hy').1
      have h2 := (B.hasFDerivAt.comp y (h1.sub_const p.1))
      exact ((hasFDerivAt_id y).sub h2).hasFDerivWithinAt
    have hb : ∀ y ∈ closedBall (0 : E2) ρ,
        ‖ContinuousLinearMap.id ℝ E2 - B.comp (fderiv ℝ (p1nnF z c t p.2) (κ₀ + y))‖ ≤ 1 / 2 :=
      fun y hy => hBsmall _ (hDer p.2 hp y (mem_closedBall_zero_iff.1 hy)).2
    exact (convex_closedBall (0 : E2) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
      (mem_closedBall_zero_iff.2 hm) (mem_closedBall_zero_iff.2 hl)
  have hMap : ∀ p ∈ O, ∀ l : E2, ‖l‖ ≤ ρ → ‖T p l‖ ≤ ρ := by
    intro p hp l hl
    have h1 := hLip p hp.2 l 0 hl (by simp [hρ0.le])
    have h0X : ‖(κ₀ + 0) - κ₀‖ ≤ ρ := by simp [hρ0.le]
    obtain ⟨-, h2, -, -⟩ := H p.2 hp.2 _ h0X
    have h3 : ‖T p 0‖ ≤ ‖B‖ * (ε₁ + s) := by
      have e : T p 0 = -B (p1nnF z c t p.2 (κ₀ + 0) - p.1) := by simp [hT]
      rw [e, norm_neg]
      refine (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have e2 : p1nnF z c t p.2 (κ₀ + 0) - p.1 = (p1nnF z c t p.2 (κ₀ + 0) - p1nnV0 z c t (κ₀ + 0)) +
          (p1nnV0 z c t κ₀ - p.1) := by simp
      rw [e2]
      refine (norm_add_le _ _).trans (add_le_add h2.le ?_)
      rw [norm_sub_rev]
      exact hp.1.le
    have h4 : ‖B‖ * (ε₁ + s) ≤ ρ / 2 := by
      calc ‖B‖ * (ε₁ + s) ≤ Mb * (ρ / (4 * Mb) + ρ / (4 * Mb)) :=
            mul_le_mul hBM (add_le_add hε₁a le_rfl) (by positivity) hMb0.le
        _ = ρ / 2 := by field_simp; ring
    have h5 := norm_add_le (T p l - T p 0) (T p 0)
    rw [sub_add_cancel] at h5
    rw [sub_zero] at h1
    linarith
  have hfixIff : ∀ p : ((ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)) 0, ∀ l : E2,
      T p l = l ↔ p1nnF z c t p.2 (κ₀ + l) = p.1 := by
    intro p l
    constructor
    · intro h
      have h1 : B (p1nnF z c t p.2 (κ₀ + l) - p.1) = 0 := by
        have : l - B (p1nnF z c t p.2 (κ₀ + l) - p.1) = l := h
        exact sub_eq_self.1 this
      have h2 := congrArg A₀ h1
      rw [p1nsi_apply_inverse hinj, map_zero] at h2
      exact sub_eq_zero.1 h2
    · intro h
      simp only [hT, h, sub_self, map_zero, sub_zero]
  -- the solution
  set g : ((ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)) 0 → E2 :=
    fun p => Classical.epsilon fun l : E2 => ‖l‖ ≤ ρ ∧ T p l = l with hg
  have hgs : ∀ p ∈ O, ‖g p‖ ≤ ρ ∧ T p (g p) = g p := fun p hp =>
    Classical.epsilon_spec (p1nn_fix hρ0.le (hMap p hp) (hLip p hp.2))
  have hgU : ∀ p ∈ O, ‖g p‖ ≤ ρ ∧
      p1nnU0 c p.2 (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + g p))) ∈
        (extChartAt 𝓘(ℝ, E2) t).source ∧ p1nnF z c t p.2 (κ₀ + g p) = p.1 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hgs p hp
    have hX : ‖(κ₀ + g p) - κ₀‖ ≤ ρ := by rwa [add_sub_cancel_left]
    exact ⟨h1, (H p.2 hp.2 _ hX).1, (hfixIff p _).1 h2⟩
  have huniq : ∀ p ∈ O, ∀ l : E2, ‖l‖ ≤ ρ → p1nnF z c t p.2 (κ₀ + l) = p.1 → l = g p :=
    fun p hp l hl hF => p1nn_fix_unique (hLip p hp.2) hl (hgs p hp).1 ((hfixIff p l).2 hF)
      (hgs p hp).2
  -- the equation as an sc-map
  have hρs : 0 < 2 * ρ / A.ε i := by positivity
  have hqρ : ∀ κ ∈ ball κ₀ (2 * ρ), dist (p1nnQ i κ) (p1nnQ i κ₀) < 2 * ρ / A.ε i := by
    intro κ hκ'
    rw [mem_ball, dist_eq_norm] at hκ'
    obtain ⟨e1, e2⟩ := p1nnQ_sub (A := A) i κ κ₀
    have hb : ∀ j : Fin 2, |(A.ε i)⁻¹ * (κ - κ₀) j| < 2 * ρ / A.ε i := fun j => by
      rw [abs_mul, abs_inv, abs_of_pos hε, inv_mul_eq_div]
      exact div_lt_div_of_pos_right ((p1nn_coord_le _ j).trans_lt hκ') hε
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, e1, e2, add_sub_cancel_left,
      add_sub_cancel_left]
    exact max_lt (hb 0) (hb 1)
  have hD' : ball (p1nnQ i κ₀) (2 * (2 * ρ / A.ε i)) ⊆ discD := by
    intro p hp
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
    have h4 : 2 * (2 * ρ / A.ε i) ≤ 1 / 32 := by
      rw [mul_div_assoc', div_le_iff₀ hε]; linarith
    have k1 := abs_lt.1 (hp.1.trans_le h4)
    have k2 := abs_lt.1 (hp.2.trans_le h4)
    change p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8
    set a := (p1nnQ i κ₀).1
    set b := (p1nnQ i κ₀).2 - 1 / 2
    have ha : p.1 = a + (p.1 - a) := by ring
    have hb : p.2 - 1 / 2 = b + (p.2 - (p1nnQ i κ₀).2) := by ring
    rw [ha, hb]
    have d1 : (p.1 - a) ^ 2 ≤ 1 / 1024 := by nlinarith
    have d2 : (p.2 - (p1nnQ i κ₀).2) ^ 2 ≤ 1 / 1024 := by nlinarith
    nlinarith [sq_nonneg (a / 2 - 2 * (p.1 - a)), sq_nonneg (b / 2 - 2 * (p.2 - (p1nnQ i κ₀).2))]
  have hRd := p1nn_rd_isScSmooth hA δ h0 hmono hD i isOpen_ball κ₀
    ((contDiff_p1nnQ (A := A) i).contDiffOn) hρs hqρ hD'
  have hVo : IsOpen (p1emV (ball κ₀ (2 * ρ)) κ₀) :=
    isOpen_ball.preimage (continuous_const.add continuous_id)
  obtain ⟨hUo, hF⟩ := p1nsi_isScSmooth_Fq (P := E2) hVo hRd (isOpen_p1nnW z c t κ₀)
    (contDiffOn_p1nnPhi z c t κ₀)
  have hFc := (hF 0).continuousOn_base
  -- continuity of the equation in `(π, x)` at a fixed point
  have hTc : ∀ p₀ ∈ O, ∀ m : E2, ‖m‖ ≤ ρ → ContinuousAt (fun p => T p m) p₀ := by
    intro p₀ hp₀ m hm
    have hX : ‖(κ₀ + m) - κ₀‖ ≤ ρ := by rwa [add_sub_cancel_left]
    have hmem : ((p₀.1, p₀.2), m) ∈ p1nsiUq (P := E2) (p1emV (ball κ₀ (2 * ρ)) κ₀)
        (p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀) (p1nnW z c t κ₀) := by
      rw [p1nn_mem_Uq hA δ h0 hmono hD hz]
      refine ⟨?_, (H p₀.2 hp₀.2 _ hX).1⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith
    have h1 : ContinuousAt (p1nsiFq (P := E2) (p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀)
        (p1nnPhi z c t κ₀)) ((p₀.1, p₀.2), m) := hFc.continuousAt (hUo.mem_nhds hmem)
    have h2 : ContinuousAt (fun p : ((ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)) 0 =>
        (((p.1, p.2), m) : (((ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)).prod
          (ScBanach.const E2)) 0)) p₀ :=
      (continuous_id.prodMk continuous_const).continuousAt
    have h3 : ContinuousAt (fun p : ((ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)) 0 =>
        p1nsiFq (P := E2) (p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀) (p1nnPhi z c t κ₀)
          ((p.1, p.2), m)) p₀ :=
      ContinuousAt.comp (g := p1nsiFq (P := E2) (p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀)
        (p1nnPhi z c t κ₀)) (f := fun p : ((ScBanach.const E2).prod
          (p1NEuSc hA δ h0 hmono hD)) 0 => (((p.1, p.2), m) : (((ScBanach.const E2).prod
            (p1NEuSc hA δ h0 hmono hD)).prod (ScBanach.const E2)) 0)) h1 h2
    have e : (fun p => T p m) = fun p : ((ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)) 0 =>
        m - B (p1nsiFq (P := E2) (p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀) (p1nnPhi z c t κ₀)
          ((p.1, p.2), m)) := by
      funext p
      rw [p1nn_Fq_eq hA δ h0 hmono hD hz]
      rfl
    rw [e]
    exact continuousAt_const.sub (B.continuous.continuousAt.comp h3)
  have hgc : ContinuousOn g O := by
    intro p₀ hp₀
    rw [Metric.continuousWithinAt_iff]
    intro e he
    obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.1 (hTc p₀ hp₀ (g p₀) (hgs p₀ hp₀).1) (e / 2)
      (by positivity)
    refine ⟨d, hd, fun {p} hp hpd => ?_⟩
    have h1 := p1nn_fix_dist (hLip p hp.2) (hgs p hp).1 (hgs p₀ hp₀).1 (hgs p hp).2
      (hgs p₀ hp₀).2
    have h2 := hd' hpd
    rw [dist_eq_norm] at h2 ⊢
    linarith
  -- sc-smoothness
  have hgU' : ∀ p ∈ O, (p, g p) ∈ p1nsiUq (P := E2) (p1emV (ball κ₀ (2 * ρ)) κ₀)
      (p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀) (p1nnW z c t κ₀) := by
    intro p hp
    obtain ⟨h1, h2, -⟩ := hgU p hp
    have : ((p.1, p.2), g p) ∈ p1nsiUq (P := E2) (p1emV (ball κ₀ (2 * ρ)) κ₀)
        (p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀) (p1nnW z c t κ₀) := by
      rw [p1nn_mem_Uq hA δ h0 hmono hD hz]
      refine ⟨?_, h2⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith
    exact this
  have hFg : ∀ p ∈ O, p1nsiFq (P := E2) (p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀)
      (p1nnPhi z c t κ₀) (p, g p) = 0 := by
    intro p hp
    have e := p1nn_Fq_eq hA δ h0 hmono hD hz c t κ₀ p.1 p.2 (g p)
    change p1nsiFq (P := E2) (p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀) (p1nnPhi z c t κ₀)
      ((p.1, p.2), g p) = 0
    rw [e]
    exact sub_eq_zero.2 (hgU p hp).2.2
  have hInj : P1nsiInj O (p1nsiFq (P := E2) (p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀)
      (p1nnPhi z c t κ₀)) g := by
    intro y hy
    set p := ((ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)).toBase 1 y with hp
    obtain ⟨h1, h2⟩ := hDer p.2 hy.2 (g p) (hgs p hy).1
    refine ⟨fderiv ℝ (p1nnF z c t p.2) (κ₀ + g p), ?_, ?_⟩
    · have e : (fun l => p1nsiFq (P := E2) (p1nnRd hA δ h0 hmono hD i (p1nnQ i) κ₀)
          (p1nnPhi z c t κ₀) (p, l)) = fun l => p1nnF z c t p.2 (κ₀ + l) - p.1 := by
        funext l
        exact p1nn_Fq_eq hA δ h0 hmono hD hz c t κ₀ p.1 p.2 l
      rw [e]
      exact h1.sub_const _
    · intro v w hvw
      have hn := hBsmall _ h2
      have key : ∀ u : E2, fderiv ℝ (p1nnF z c t p.2) (κ₀ + g p) u = 0 → u = 0 := by
        intro u hu
        have e1 : (ContinuousLinearMap.id ℝ E2 - B.comp (fderiv ℝ (p1nnF z c t p.2)
            (κ₀ + g p))) u = u := by simp [hu]
        have e2 := (ContinuousLinearMap.le_opNorm _ u).trans
          (mul_le_mul_of_nonneg_right hn (norm_nonneg u))
        rw [e1] at e2
        exact norm_eq_zero.1 (by linarith [norm_nonneg u])
      have := key (v - w) (by rw [map_sub, hvw, sub_self])
      exact sub_eq_zero.1 this
  have hsm := p1nn_sharp_isScSmooth hA δ h0 hmono hD i isOpen_ball κ₀
    ((contDiff_p1nnQ (A := A) i).contDiffOn) hρs hqρ hD' (isOpen_p1nnW z c t κ₀)
    (contDiffOn_p1nnPhi z c t κ₀) (isOpen_p1nnO hA δ h0 hmono hD z c κ₀ r s) hgc hgU' hFg hInj
  exact ⟨r, s, ρ, g, hr, hs0, hρ0, hgU, huniq, hgc, hsm⟩


/-- **The stabilization point over `a = 0` is unique on the whole main sphere**: with `g` of
`p1nn_q0`, there is `r₁ > 0` such that for `(π, x) ∈ O` with `π = ψ_t(t)` and `‖x‖ < r₁`, every
point `y` of the main sphere with `u_x(inl y) = t` is `ψ_z⁻¹(κ₀ + g(π, x))`. -/
theorem p1nn_q0_pt {i : Fin A.nd} {z : S2} (hz : A.center i = Sum.inl z) (c : p1Conf3)
    (κ₀ : E2) (hκ : (p1nnQ i κ₀).1 ^ 2 + ((p1nnQ i κ₀).2 - 1 / 2) ^ 2 ≤ 1 / 16)
    (hN : (extChartAt 𝓘(ℝ, E2) z).symm κ₀ ∉ p1nzpN A) :
    ∃ (r s ρ : ℝ) (g : ((ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)) 0 → E2),
      0 < r ∧ 0 < s ∧ 0 < ρ ∧
      (∀ p ∈ p1nnO hA δ h0 hmono hD z c κ₀ r s, ‖g p‖ ≤ ρ ∧
        p1nnU0 c p.2 (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + g p))) ∈
          (extChartAt 𝓘(ℝ, E2) (p1nnT z c κ₀)).source ∧
        p1nnF z c (p1nnT z c κ₀) p.2 (κ₀ + g p) = p.1) ∧
      (∀ p ∈ p1nnO hA δ h0 hmono hD z c κ₀ r s, ∀ l : E2, ‖l‖ ≤ ρ →
        p1nnF z c (p1nnT z c κ₀) p.2 (κ₀ + l) = p.1 → l = g p) ∧
      ContinuousOn g (p1nnO hA δ h0 hmono hD z c κ₀ r s) ∧
      IsScSmooth (F := ScBanach.const E2) (p1nnO hA δ h0 hmono hD z c κ₀ r s) g ∧
      ∃ r₁ > 0, ∀ p ∈ p1nnO hA δ h0 hmono hD z c κ₀ r s, ‖p.2‖ < r₁ →
        (p.1 : E2) = extChartAt 𝓘(ℝ, E2) (p1nnT z c κ₀) (p1nnT z c κ₀) → ∀ y : S2,
          p1nnU0 c p.2 (Sum.inl y) = p1nnT z c κ₀ →
            y = (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + g p) := by
  obtain ⟨r, s, ρ, g, hr, hs, hρ, hgU, huniq, hgc, hsm⟩ :=
    p1nn_q0 hA δ h0 hmono hD hz c κ₀ hκ hN
  obtain ⟨r₁, hr₁, H⟩ := p1nn_q0_near hA δ h0 hmono hD z c κ₀ hN hρ
  refine ⟨r, s, ρ, g, hr, hs, hρ, hgU, huniq, hgc, hsm, r₁, hr₁, fun p hp hx hπ y hy => ?_⟩
  obtain ⟨h1, h2⟩ := H p.2 hx y hy
  have hl : extChartAt 𝓘(ℝ, E2) z y - κ₀ = g p := by
    refine huniq p hp _ h2.le ?_
    rw [add_sub_cancel, hπ, p1nnF, (extChartAt 𝓘(ℝ, E2) z).left_inv h1, hy]
  rw [← hl, add_sub_cancel, (extChartAt 𝓘(ℝ, E2) z).left_inv h1]

include hA in
/-- **The hypotheses of `p1nn_q0` are satisfiable**: the antipode `−e₂` of the node lies in the
core of a disc centred on the main sphere and outside the neck region. -/
theorem p1nn_q0_hyp :
    ∃ (i : Fin A.nd) (z : S2) (κ₀ : E2), A.center i = Sum.inl z ∧
      (p1nnQ i κ₀).1 ^ 2 + ((p1nnQ i κ₀).2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
      (extChartAt 𝓘(ℝ, E2) z).symm κ₀ ∉ p1nzpN A := by
  obtain ⟨k, p, hp, hkp⟩ := p1nzp_cover hA (fun h => p1nzp_N_ne A h rfl)
  have hε := (A.ε_pos k).ne'
  rcases hc : A.center k with z | w
  · refine ⟨k, z, twoSpheres.place (A.center k) (A.ε k) p, hc, ?_, ?_⟩
    · rw [p1nnQ, placeInv_place _ hε]; exact hp
    · have e : (Sum.inl (-pt 2) : twoSpheres.S) = Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm
          (twoSpheres.place (A.center k) (A.ε k) p)) := by
        rw [hkp]
        unfold NodalSurface.discPt
        rw [hc]
        exact congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M' := S2) z) _
      rw [← Sum.inl_injective e]
      exact fun h => p1nzp_N_ne A h rfl
  · exfalso
    unfold NodalSurface.discPt at hkp
    rw [hc] at hkp
    exact Sum.inl_ne_inr (hkp.trans
      (congrFun (extChartAt_inr_symm (I := 𝓘(ℝ, E2)) (M := S2) w) _))

end Sol

end GWMemoir
