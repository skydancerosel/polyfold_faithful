import GWMemoir.P1GlGl20

/-!
# The model at a smooth centre: the point `y♯` is sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 72–75) and Theorem 1.12 (p. 9), for genus `0`, three marked points and `Q = S²`.

For the inverse of the one-node chart into the model at a smooth centre `C`, the point `y♯`
where `ex(u, ξ)` takes a given value solves an equation `Φ(π, λ, Γ ξ_x(y(κ₀ + λ))) = 0` in the
coordinates `λ` of a disc of the atlas of `u`.  As `GWMemoir.p1nsi_sharp_isScSmooth` does at
`u = id`:

* **`p1g21_sharp_isScSmooth`**: for moving strip coordinates as in `p1g20_rd_isScSmooth`, `Φ`
  `C^∞` on an open `W ⊆ P × Λ × ℝ²`, and a continuous `g` on an open `O ⊆ P ⊕ C.W` with
  `Φ(π, g, Γ ξ_x(y(κ₀ + g))) = 0` and injective partial derivatives along `Λ` on level `1`, `g`
  is sc-smooth on `O`;
* `p1g21_sharp_witness`: the hypotheses hold for `Φ(π, λ, w) = λ`, `g = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

section Sharp

variable (C : P1ggCentre) {P Λ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- **The point `y♯` of the model at a smooth centre, in the coordinates of a disc, is
sc-smooth.** -/
theorem p1g21_sharp_isScSmooth (i : Fin C.A.nd) {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) (κ₀ : Λ)
    {q : Λ → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q Λ₀) {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ) (hD : ball q₀ (2 * ρ) ⊆ discD)
    {W : Set (P × Λ × E2)} (hW : IsOpen W) {Φ : P × Λ × E2 → Λ} (hΦ : ContDiffOn ℝ ∞ Φ W)
    {O : Set (((ScBanach.const P).prod C.W) 0)} (hO : IsOpen O)
    {g : ((ScBanach.const P).prod C.W) 0 → (ScBanach.const Λ) 0} (hg : ContinuousOn g O)
    (hgU : ∀ x ∈ O, (x, g x) ∈ p1nsiUq (p1emV Λ₀ κ₀) (p1g20Rd C i q κ₀) W)
    (hFg : ∀ x ∈ O, p1nsiFq (p1g20Rd C i q κ₀) Φ (x, g x) = 0)
    (hA' : P1nsiInj O (p1nsiFq (p1g20Rd C i q κ₀) Φ) g) :
    IsScSmooth (F := ScBanach.const Λ) O g :=
  p1nsi_point_isScSmooth (hΛ.preimage (continuous_const.add continuous_id))
    (p1g20_rd_isScSmooth C i hΛ κ₀ hq hρ hqρ hD) hW hΦ hO hg hgU hFg hA'

/-- **Witness for `p1g21_sharp_isScSmooth`**: with `q(κ) = (κ/32, 1/2)`, `κ ∈ (−1, 1)`,
`Φ(π, λ, w) = λ` on `W = P × ℝ × ℝ²`, `O` everything and `g = 0`, all hypotheses hold. -/
theorem p1g21_sharp_witness (i : Fin C.A.nd) :
    IsScSmooth (F := ScBanach.const ℝ)
      (univ : Set (((ScBanach.const P).prod C.W) 0)) fun _ => (0 : ℝ) := by
  obtain ⟨h1, h2, h3, -⟩ := p1em_witness_hyp
  refine p1g21_sharp_isScSmooth C i isOpen_ball 0 h1 (by norm_num) h2 h3 isOpen_univ
    (Φ := fun w : P × ℝ × E2 => w.2.1) (contDiff_fst.comp contDiff_snd).contDiffOn isOpen_univ
    continuousOn_const (fun x _ => ⟨?_, mem_univ _⟩) (fun _ _ => rfl) fun x _ => ?_
  · change (0 : ℝ) + 0 ∈ ball (0 : ℝ) 1
    simp
  · refine ⟨ContinuousLinearMap.id ℝ ℝ, ?_, fun _ _ h => h⟩
    change HasFDerivAt (fun y : ℝ => y) _ _
    exact hasFDerivAt_id _

end Sharp

end GWMemoir
