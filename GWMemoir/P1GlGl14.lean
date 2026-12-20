import GWMemoir.P1GlGl13
import GWMemoir.P1NSmTo16

/-!
# The one-node chart into the model at a smooth centre: the coefficients

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), Proposition 4.12 and Theorem 5.7 (pp. 107, 164–169: the composition with smooth
functions), for genus `0`, three marked points and `Q = S²`.

At a point `x = (a, η)` of a ghost-bubble chart `N_s` with `0 < |a| < 1/2`, the map of the object
read on `sphere3` is `y ↦ M_c N(K)`, `K = p1nsKE a Θ_a(y) A_x(y) Z_x(y)`
(`p1nstNorm_eq_KE`, `GWMemoir.P1NSmTo8`), with the inputs `A_x`, `Z_x` of `GWMemoir.P1NSmTo9`.
In the model at a smooth centre `u : S² → S²` this object is the section
`y ↦ ex_{u(y)}⁻¹(M_c N(K))`.  This file gives the coefficients of the composition operator of
`GWMemoir.P1NSmTo5` which compute that section in the disc of centre `z` of an atlas of `sphere3`
whose discs lie in the charts for `u`:

  `g_k(P) = χ(p) · ρ(λ) · ρ_K(|K|²) · σ_m(⟪u(y), T⟫) · e_k*(p1g6T (u z) (ψ_{u(z)}(u y), T))`,

with `y = ψ_z⁻¹(place(p))`, `T = M_c N(K)` (`p1g14Tg`) and `p1g6T` the chart reading of
`ex⁻¹` of `GWMemoir.P1GlGl6`.  Unlike the coefficients of `GWMemoir.P1NSmTo10` there is no
normalization by the triple of values at the marked points; only the gluing parameter is read
from the parameters `λ`.

* `p1g14Tg s c (a, y, A, Z) = M_c N(p1nsKE a Θ_a(y) A Z)`, **`contMDiffAt_p1g14Tg`**;
* `p1g14A`, `p1g14Y`, `p1g14K`, `p1g14T`, `p1g14Xu`, `p1g14In`: the readings of a point of the
  coefficients; `p1g14LamU`: the parameters with `0 < |a| < 1/2`;
* **`contDiff_p1g14G`**: the coefficient is `C^∞` when the discs of `z` lie in the chart of `S²` at
  `u(z)`, for a smooth `ρ` supported in `p1g14LamU` and `m > 0`; `p1g14G_zero`;
* `p1g14Coef`: the coefficients of all discs as a `P1nsCoef`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The glued point -/

section Tg

variable (s : Fin 3) (c : p1Conf3)

/-- **The glued point** `M_c N(p1nsKE a Θ_a(y) A Z)` at `w = (a, y, A, Z)`. -/
def p1g14Tg (w : ℂ × S2 × E3 × E2) : S2 :=
  p1Mob c (retr (p1nsKE stdCutoff w.1 (p1nsThf s (w.1, w.2.1)) w.2.2.1 w.2.2.2))

/-- The model of `ℂ × S² × ℝ³ × ℝ²`. -/
abbrev p1g14IM : ModelWithCorners ℝ (ℂ × E2 × E3 × E2)
    (ModelProd ℂ (ModelProd E2 (ModelProd E3 E2))) :=
  𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))

/-- The blended point `p1nsKE a Θ_a(y) A Z` at `w = (a, y, A, Z)`. -/
def p1g14KE (w : ℂ × S2 × E3 × E2) : E3 :=
  p1nsKE stdCutoff w.1 (p1nsThf s (w.1, w.2.1)) w.2.2.1 w.2.2.2

theorem contMDiffAt_p1g14KE {w : ℂ × S2 × E3 × E2} (ha : w.1 ∈ t4kΛ) :
    ContMDiffAt p1g14IM 𝓘(ℝ, E3) ∞ (p1g14KE s) w := by
  have hy : ContMDiffAt p1g14IM 𝓘(ℝ, E2) ∞ (fun w : ℂ × S2 × E3 × E2 => w.2.1) w :=
    contMDiffAt_fst.comp w contMDiffAt_snd
  have hpair : ContMDiffAt p1g14IM (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
      (fun w : ℂ × S2 × E3 × E2 => (w.1, w.2.1)) w :=
    contMDiffAt_fst.prodMk hy
  have hth : ContMDiffAt p1g14IM 𝓘(ℝ, E2) ∞
      (fun w : ℂ × S2 × E3 × E2 => p1nsThf s (w.1, w.2.1)) w :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (g := p1nsThf s) w
      (contMDiffAt_p1nsThf s ha _) hpair
  have hA : ContMDiffAt p1g14IM 𝓘(ℝ, E3) ∞ (fun w : ℂ × S2 × E3 × E2 => w.2.2.1) w :=
    contMDiffAt_fst.comp w (contMDiffAt_snd.comp w contMDiffAt_snd)
  have hZ : ContMDiffAt p1g14IM 𝓘(ℝ, E2) ∞ (fun w : ℂ × S2 × E3 × E2 => w.2.2.2) w :=
    contMDiffAt_snd.comp w (contMDiffAt_snd.comp w contMDiffAt_snd)
  have hin : ContMDiffAt p1g14IM (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))) ∞
      (fun w : ℂ × S2 × E3 × E2 => (w.1, p1nsThf s (w.1, w.2.1), w.2.2.1, w.2.2.2)) w :=
    contMDiffAt_fst.prodMk (hth.prodMk (hA.prodMk hZ))
  have hKE := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))))
    (g := fun q : ℂ × S2 × E3 × E2 => p1nsKE stdCutoff q.1 q.2.1 q.2.2.1 q.2.2.2) w
    (contMDiffAt_p1nsKE isCutoff_stdCutoff ha.1 _ _ _) hin
  exact hKE

/-- **The glued point is jointly `C^∞`** at `0 < |a| < 1/2` where `p1nsKE ≠ 0`. -/
theorem contMDiffAt_p1g14Tg {w : ℂ × S2 × E3 × E2} (ha : w.1 ∈ t4kΛ)
    (hK : p1g14KE s w ≠ 0) : ContMDiffAt p1g14IM 𝓘(ℝ, E2) ∞ (p1g14Tg s c) w :=
  ContMDiffAt.comp w ((contMDiff_p1Mob_left c).contMDiffAt)
    (ContMDiffAt.comp w (ncM_contMDiffAt_retr hK) (contMDiffAt_p1g14KE s ha))

lemma p1g14Tg_eq (w : ℂ × S2 × E3 × E2) : p1g14Tg s c w = p1Mob c (retr (p1g14KE s w)) := rfl

end Tg

/-! ## 2. The readings of a point of the coefficients -/

section Read

variable (s : Fin 3) (c : p1Conf3) (z : S2) (ε : ℝ)

/-- The gluing parameter `a` of the parameters `λ` of a point of the coefficients. -/
def p1g14A (P : P1nsPS) : ℂ := (p1nsEnc.symm (p1nsLamOf P)).1

/-- The point `y = ψ_z⁻¹(place(p))` of `S²` at the strip point of a point of the coefficients. -/
def p1g14Y (P : P1nsPS) : S2 := (extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε (p1nsPtOf P))

/-- **The point `(a, y, A, Z)`** read from a point of the coefficients. -/
def p1g14W (P : P1nsPS) : ℂ × S2 × E3 × E2 :=
  (p1g14A P, p1g14Y z ε P, p1nsAOf P, p1nsZOf P)

lemma contDiff_p1g14A : ContDiff ℝ ∞ p1g14A :=
  contDiff_fst.comp (p1nsEnc.symm.contDiff.comp p1nsLamOf.contDiff)

lemma contMDiff_p1g14Y : ContMDiff 𝓘(ℝ, P1nsPS) 𝓘(ℝ, E2) ∞ (p1g14Y z ε) :=
  (contMDiff_s2_symm z).comp ((contDiff_p1nsPl z ε).comp p1nsPtOf.contDiff).contMDiff

lemma contMDiff_p1g14W : ContMDiff 𝓘(ℝ, P1nsPS) p1g14IM ∞ (p1g14W z ε) := fun P =>
  contDiff_p1g14A.contMDiff.contMDiffAt.prodMk ((contMDiff_p1g14Y z ε P).prodMk
    (p1nsAOf.contDiff.contMDiff.contMDiffAt.prodMk p1nsZOf.contDiff.contMDiff.contMDiffAt))

/-- The blended point `K` at a point of the coefficients. -/
abbrev p1g14K (P : P1nsPS) : E3 := p1g14KE s (p1g14W z ε P)

/-- The glued point `T = M_c N(K)` at a point of the coefficients. -/
abbrev p1g14T (P : P1nsPS) : S2 := p1g14Tg s c (p1g14W z ε P)

variable (u : sphere3.S → S2)

/-- `ψ_{u(z)}(u(y))`. -/
def p1g14Xu (P : P1nsPS) : E2 := extChartAt 𝓘(ℝ, E2) (u z) (u (p1g14Y z ε P))

/-- The inner product `⟪u(y), T⟫`, read through the chart at `u(z)`. -/
def p1g14In (P : P1nsPS) : ℝ :=
  inner ℝ (s2Inc (u z) (p1g14Xu z ε u P)) ((p1g14T s c z ε P : S2) : E3)

/-- The parameters with `0 < |a| < 1/2`. -/
def p1g14LamU : Set (Fin 8 → ℝ) := {l | (p1nsEnc.symm l).1 ∈ t4kΛ}

lemma isOpen_p1g14LamU : IsOpen p1g14LamU :=
  isOpen_t4kΛ.preimage (continuous_fst.comp p1nsEnc.symm.continuous)

end Read

/-! ## 3. The coefficients -/

section Coef

variable (s : Fin 3) (c : p1Conf3) (z : S2) (ε : ℝ) (u : sphere3.S → S2)
  (ρ : (Fin 8 → ℝ) → ℝ) (m : ℝ)

/-- The factor of the coefficient after `χ(p)`. -/
def p1g14Gt (k : Fin (Module.finrank ℝ E2)) (P : P1nsPS) : ℝ :=
  ρ (p1nsLamOf P) * (p1nsRK (‖p1g14K s z ε P‖ ^ 2) * (p1nsSig m (p1g14In s c z ε u P) *
    crd k (p1g6T (u z) (p1g14Xu z ε u P, ((p1g14T s c z ε P : S2) : E3)))))

/-- **The coefficient** in the disc of centre `z` and scale `ε`, for the centre `u`. -/
def p1g14G (k : Fin (Module.finrank ℝ E2)) (P : P1nsPS) : ℝ :=
  chiP (p1nsPtOf P) * p1g14Gt s c z ε u ρ m k P

lemma p1g14G_zero (k : Fin (Module.finrank ℝ E2)) : p1g14G s c z ε u ρ m k 0 = 0 := by
  rw [p1g14G, map_zero, chiP_zero, zero_mul]

variable {s c z ε u ρ m}

/-- The open set where `u(y)` lies in the chart at `u(z)`. -/
def p1g14O (z : S2) (ε : ℝ) (u : sphere3.S → S2) : Set P1nsPS :=
  {P | u (p1g14Y z ε P) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source}

lemma isOpen_p1g14O (hu : Continuous u) : IsOpen (p1g14O z ε u) :=
  (isOpen_extChartAt_source (u z)).preimage (hu.comp (contMDiff_p1g14Y z ε).continuous)

lemma contDiffAt_p1g14Xu (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {P : P1nsPS}
    (hP : P ∈ p1g14O z ε u) : ContDiffAt ℝ ∞ (p1g14Xu z ε u) P := by
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (u z)) (u (p1g14Y z ε P)) :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hP)
  have h3 := h2.comp _ (hu (p1g14Y z ε P))
  exact (h3.comp P (contMDiff_p1g14Y z ε P)).contDiffAt

/-- **The factor after `χ(p)` is `C^∞` on `p1g14O`.** -/
theorem contDiffOn_p1g14Gt (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1g14LamU) (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiffOn ℝ ∞ (p1g14Gt s c z ε u ρ m k) (p1g14O z ε u) := by
  intro P hPO
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h1 : p1nsLamOf P ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ns_eventually_zero p1nsLamOf.continuous.continuousAt h1 _
  have hU : (p1g14W z ε P).1 ∈ t4kΛ := hρs h1
  have hW := contMDiff_p1g14W z ε P
  have hK := (contMDiffAt_p1g14KE s hU).comp P hW
  have hKc : ContinuousAt (fun P => ‖p1g14K s z ε P‖ ^ 2) P := (hK.continuousAt.norm).pow 2
  by_cases h2 : ‖p1g14K s z ε P‖ ^ 2 ∈ tsupport p1nsRK
  swap
  · have e := p1ns_eventually_zero hKc h2 (fun P => p1nsSig m (p1g14In s c z ε u P) *
      crd k (p1g6T (u z) (p1g14Xu z ε u P, ((p1g14T s c z ε P : S2) : E3))))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1g14Gt]
    rw [show p1nsRK (‖p1g14K s z ε P'‖ ^ 2) * _ = 0 from hP', mul_zero]
  have hK0 : p1g14KE s (p1g14W z ε P) ≠ 0 := by
    intro h0
    have := tsupport_p1nsRK h2
    rw [show p1g14K s z ε P = 0 from h0, norm_zero] at this
    norm_num at this
  have hT := (contMDiffAt_p1g14Tg s c hU hK0).comp P hW
  have hTc : ContDiffAt ℝ ∞ (fun P => ((p1g14T s c z ε P : S2) : E3)) P :=
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp P hT).contDiffAt
  have hX := contDiffAt_p1g14Xu hu hPO
  have hIn : ContDiffAt ℝ ∞ (p1g14In s c z ε u) P :=
    ((contDiff_s2Inc (u z)).contDiffAt.comp P hX).inner ℝ hTc
  by_cases h3 : p1g14In s c z ε u P ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ns_eventually_zero hIn.continuousAt h3
      (fun P => crd k (p1g6T (u z) (p1g14Xu z ε u P, ((p1g14T s c z ε P : S2) : E3))))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1g14Gt, show p1nsSig m (p1g14In s c z ε u P') * _ = 0 from hP', mul_zero, mul_zero]
  have hI0 : p1g14In s c z ε u P ≠ 0 := (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hT6 : ContDiffAt ℝ ∞ (p1g6T (u z)) (p1g14Xu z ε u P, ((p1g14T s c z ε P : S2) : E3)) :=
    contDiffAt_p1g6T (u z) hI0
  have hO : ContDiffAt ℝ ∞
      (fun P => p1g6T (u z) (p1g14Xu z ε u P, ((p1g14T s c z ε P : S2) : E3))) P :=
    hT6.comp (f := fun P => (p1g14Xu z ε u P, ((p1g14T s c z ε P : S2) : E3))) P (hX.prodMk hTc)
  have hρP : ContDiffAt ℝ ∞ (fun P => ρ (p1nsLamOf P)) P :=
    (hρ.comp p1nsLamOf.contDiff).contDiffAt
  have hKP : ContDiffAt ℝ ∞ (fun P => p1nsRK (‖p1g14K s z ε P‖ ^ 2)) P :=
    contDiff_p1nsRK.contDiffAt.comp P ((contMDiffAt_iff_contDiffAt.1 hK).norm_sq ℝ)
  have hIP : ContDiffAt ℝ ∞ (fun P => p1nsSig m (p1g14In s c z ε u P)) P :=
    (contDiff_p1nsSig m).contDiffAt.comp P hIn
  exact hρP.mul (hKP.mul (hIP.mul ((crdL k).contDiff.contDiffAt.comp P hO)))

/-- **The coefficient is `C^∞`** when the discs of `z` lie in the chart of `S²` at `u(z)`, for a
smooth `ρ` supported in `p1g14LamU` and `m > 0`. -/
theorem contDiff_p1g14G (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1g14LamU) (hm : 0 < m)
    (hD : ∀ p ∈ KP, u (sphere3.discPt z ε p) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1g14G s c z ε u ρ m k) :=
  s2_contDiff_mul_of_closed (K := p1nsPtOf ⁻¹' KP) (contDiff_chiP.comp p1nsPtOf.contDiff)
    (fun P hP => chiP_eq_zero hP) (isClosed_KP.preimage p1nsPtOf.continuous)
    (isOpen_p1g14O hu.continuous) (fun P hP => hD _ hP) (contDiffOn_p1g14Gt hu hρ hρs hm k)

/-- **The coefficients for the centre `u`** on an atlas of `sphere3` whose discs lie in the charts
for `u`, as a `P1nsCoef`. -/
def p1g14Coef (s : Fin 3) (c : p1Conf3) {u : sphere3.S → S2}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (As : SectionAtlas (E := E2) sphere3 ncMU)
    (hD : DiscsInChartsAt u As) (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g14LamU)
    (hm : 0 < m) : P1nsCoef As 8 where
  g i k := p1g14G s c (As.center i) (As.ε i) u ρ m k
  cd i k := contDiff_p1g14G hu hρ hρs hm (hD i) k
  g0 i k := p1g14G_zero s c (As.center i) (As.ε i) u ρ m k

end Coef

end GWMemoir
