import GWMemoir.P1GlGl34
import GWMemoir.P1TSmFin1

/-!
# The chart at `D₁₂₃` into the model at a smooth centre: the coefficients

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), Proposition 4.12 and Theorem 5.7 (pp. 107, 164–169: the composition with smooth
functions), for genus `0`, three marked points and `Q = S²`.

At a point `z = (λ, a, η)` of a chart `T` at `D₁₂₃` with `0 < |a| < 1/2`, the map of the object
read on `sphere3` is `y ↦ M_c N(K)`, `K = p1nsKE a Θ_T(a, κ)(y) A_z(y) Z_z(y)`, `κ = κ₀ + λ`
(`p1tstNorm_eq_KE`, `GWMemoir.P1TSmTo6`, with the inputs `A_z`, `Z_z` of `GWMemoir.P1TSmTo7`).
In the model at a smooth centre `u : S² → S²` this object is the section
`y ↦ ex_{u(y)}⁻¹(M_c N(K))`.  As `GWMemoir.P1GlGl14` does for the ghost-bubble charts, this file
gives the coefficients of the composition operator of `GWMemoir.P1NSmTo5` (now with `d = 10`
parameters, `GWMemoir.P1TSmTo8`) which compute that section in the disc of centre `z` of an atlas
of `sphere3` whose discs lie in the charts for `u`:
  `g_k(P) = χ(p) · ρ(λ) · ρ_K(|K|²) · σ_m(⟪u(y), T⟫) · e_k*(p1g6T (u z) (ψ_{u(z)}(u y), T))`,
with `y = ψ_z⁻¹(place(p))` and `T = M_c N(K)` (`p1g35Tg`).  The values at the three marked
points of the ghost carried by the parameters are not used.

* `p1g35Tg l c (a, κ, y, A, Z) = M_c N(p1nsKE a Θ_T(a, κ)(y) A Z)`, **`contMDiffAt_p1g35Tg`**;
* `p1g35W`, `p1g35K`, `p1g35T`, `p1g35Xu`, `p1g35In`: the readings of a point of the
  coefficients; `p1g35LamU`: the parameters with `0 < |a| < 1/2` and `P1TripLam l (κ₀ + λ)`;
* **`contDiff_p1g35G`**: the coefficient is `C^∞` when the discs of `z` lie in the chart of `S²` at
  `u(z)`, for a smooth `ρ` supported in `p1g35LamU` and `m > 0`; `p1g35G_zero`;
* `p1g35Coef`: the coefficients of all discs as a `P1nsCoef`.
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

variable (l : ℂ) (c : p1Conf3)

/-- The model of `ℂ × ℂ × S² × ℝ³ × ℝ²`. -/
abbrev p1g35IM : ModelWithCorners ℝ (ℂ × ℂ × E2 × E3 × E2)
    (ModelProd ℂ (ModelProd ℂ (ModelProd E2 (ModelProd E3 E2)))) :=
  𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))))

/-- The blended point `p1nsKE a Θ_T(a, κ)(y) A Z` at `w = (a, κ, y, A, Z)`. -/
def p1g35KE (w : ℂ × ℂ × S2 × E3 × E2) : E3 :=
  p1nsKE stdCutoff w.1 (p1tsThf l (w.1, w.2.1, w.2.2.1)) w.2.2.2.1 w.2.2.2.2

/-- **The glued point** `M_c N(p1nsKE a Θ_T(a, κ)(y) A Z)` at `w = (a, κ, y, A, Z)`. -/
def p1g35Tg (w : ℂ × ℂ × S2 × E3 × E2) : S2 := p1Mob c (retr (p1g35KE l w))

theorem contMDiffAt_p1g35KE {w : ℂ × ℂ × S2 × E3 × E2} (ha : w.1 ∈ t4kΛ)
    (hκ : P1TripLam l w.2.1) : ContMDiffAt p1g35IM 𝓘(ℝ, E3) ∞ (p1g35KE l) w := by
  have hκy : ContMDiffAt p1g35IM (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
      (fun w : ℂ × ℂ × S2 × E3 × E2 => (w.2.1, w.2.2.1)) w :=
    (contMDiffAt_fst.comp w contMDiffAt_snd).prodMk
      (contMDiffAt_fst.comp w (contMDiffAt_snd.comp w contMDiffAt_snd))
  have htr : ContMDiffAt p1g35IM (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) ∞
      (fun w : ℂ × ℂ × S2 × E3 × E2 => (w.1, w.2.1, w.2.2.1)) w :=
    contMDiffAt_fst.prodMk hκy
  have hth : ContMDiffAt p1g35IM 𝓘(ℝ, E2) ∞
      (fun w : ℂ × ℂ × S2 × E3 × E2 => p1tsThf l (w.1, w.2.1, w.2.2.1)) w :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) (g := p1tsThf l) w
      (contMDiffAt_p1tsThf l ha hκ _) htr
  have hA : ContMDiffAt p1g35IM 𝓘(ℝ, E3) ∞ (fun w : ℂ × ℂ × S2 × E3 × E2 => w.2.2.2.1) w :=
    contMDiffAt_fst.comp w (contMDiffAt_snd.comp w (contMDiffAt_snd.comp w contMDiffAt_snd))
  have hZ : ContMDiffAt p1g35IM 𝓘(ℝ, E2) ∞ (fun w : ℂ × ℂ × S2 × E3 × E2 => w.2.2.2.2) w :=
    contMDiffAt_snd.comp w (contMDiffAt_snd.comp w (contMDiffAt_snd.comp w contMDiffAt_snd))
  have hin : ContMDiffAt p1g35IM (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))) ∞
      (fun w : ℂ × ℂ × S2 × E3 × E2 =>
        (w.1, p1tsThf l (w.1, w.2.1, w.2.2.1), w.2.2.2.1, w.2.2.2.2)) w :=
    contMDiffAt_fst.prodMk (hth.prodMk (hA.prodMk hZ))
  have hKE := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))))
    (g := fun q : ℂ × S2 × E3 × E2 => p1nsKE stdCutoff q.1 q.2.1 q.2.2.1 q.2.2.2) w
    (contMDiffAt_p1nsKE isCutoff_stdCutoff ha.1 _ _ _) hin
  exact hKE

/-- **The glued point is jointly `C^∞`** at `0 < |a| < 1/2`, `P1TripLam l κ`, where
`p1nsKE ≠ 0`. -/
theorem contMDiffAt_p1g35Tg {w : ℂ × ℂ × S2 × E3 × E2} (ha : w.1 ∈ t4kΛ)
    (hκ : P1TripLam l w.2.1) (hK : p1g35KE l w ≠ 0) :
    ContMDiffAt p1g35IM 𝓘(ℝ, E2) ∞ (p1g35Tg l c) w :=
  ContMDiffAt.comp w ((contMDiff_p1Mob_left c).contMDiffAt)
    (ContMDiffAt.comp w (ncM_contMDiffAt_retr hK) (contMDiffAt_p1g35KE l ha hκ))

end Tg

/-! ## 2. The readings of a point of the coefficients -/

section Read

variable (l κ₀ : ℂ) (c : p1Conf3) (z : S2) (ε : ℝ)

/-- The point `y = ψ_z⁻¹(place(p))` of `S²` at the strip point of a point of the coefficients. -/
def p1g35Y (P : P1tsPS) : S2 := (extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε (p1tsPtOf P))

/-- **The point `(a, κ₀ + λ, y, A, Z)`** read from a point of the coefficients. -/
def p1g35W (P : P1tsPS) : ℂ × ℂ × S2 × E3 × E2 :=
  ((p1tsEnc.symm (p1tsLamOf P)).1.1, κ₀ + (p1tsEnc.symm (p1tsLamOf P)).1.2, p1g35Y z ε P,
    p1tsAOf P, p1tsZOf P)

lemma contMDiff_p1g35Y : ContMDiff 𝓘(ℝ, P1tsPS) 𝓘(ℝ, E2) ∞ (p1g35Y z ε) :=
  (contMDiff_s2_symm z).comp ((contDiff_p1nsPl z ε).comp p1tsPtOf.contDiff).contMDiff

lemma contMDiff_p1g35W : ContMDiff 𝓘(ℝ, P1tsPS) p1g35IM ∞ (p1g35W κ₀ z ε) := fun P => by
  have hdec : ContDiff ℝ ∞ fun P : P1tsPS => p1tsEnc.symm (p1tsLamOf P) :=
    p1tsEnc.symm.contDiff.comp p1tsLamOf.contDiff
  have ha : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, ℂ) ∞
      (fun P : P1tsPS => (p1tsEnc.symm (p1tsLamOf P)).1.1) P :=
    (contDiff_fst.comp (contDiff_fst.comp hdec)).contMDiff.contMDiffAt
  have hk : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, ℂ) ∞
      (fun P : P1tsPS => κ₀ + (p1tsEnc.symm (p1tsLamOf P)).1.2) P :=
    (contDiff_const.add (contDiff_snd.comp (contDiff_fst.comp hdec))).contMDiff.contMDiffAt
  exact ha.prodMk (hk.prodMk ((contMDiff_p1g35Y z ε P).prodMk
    (p1tsAOf.contDiff.contMDiff.contMDiffAt.prodMk p1tsZOf.contDiff.contMDiff.contMDiffAt)))

/-- The blended point `K` at a point of the coefficients. -/
abbrev p1g35K (P : P1tsPS) : E3 := p1g35KE l (p1g35W κ₀ z ε P)

/-- The glued point `T = M_c N(K)` at a point of the coefficients. -/
abbrev p1g35T (P : P1tsPS) : S2 := p1g35Tg l c (p1g35W κ₀ z ε P)

variable (u : sphere3.S → S2)

/-- `ψ_{u(z)}(u(y))`. -/
def p1g35Xu (P : P1tsPS) : E2 := extChartAt 𝓘(ℝ, E2) (u z) (u (p1g35Y z ε P))

/-- The inner product `⟪u(y), T⟫`, read through the chart at `u(z)`. -/
def p1g35In (P : P1tsPS) : ℝ :=
  inner ℝ (s2Inc (u z) (p1g35Xu z ε u P)) ((p1g35T l κ₀ c z ε P : S2) : E3)

/-- The parameters with `0 < |a| < 1/2` and `P1TripLam l (κ₀ + λ)`. -/
def p1g35LamU : Set (Fin 10 → ℝ) :=
  {L | (p1tsEnc.symm L).1.1 ∈ t4kΛ ∧ P1TripLam l (κ₀ + (p1tsEnc.symm L).1.2)}

lemma isOpen_p1g35LamU : IsOpen (p1g35LamU l κ₀) := by
  have h0 : Continuous fun L : Fin 10 → ℝ => p1tsEnc.symm L := p1tsEnc.symm.continuous
  have h1 : Continuous fun L : Fin 10 → ℝ => (p1tsEnc.symm L).1.1 :=
    continuous_fst.comp (continuous_fst.comp h0)
  have h2 : Continuous fun L : Fin 10 → ℝ => κ₀ + (p1tsEnc.symm L).1.2 :=
    continuous_const.add (continuous_snd.comp (continuous_fst.comp h0))
  exact (isOpen_t4kΛ.preimage h1).inter ((p1cet_isOpen_lam l).preimage h2)

end Read

/-! ## 3. The coefficients -/

section Coef

variable (l κ₀ : ℂ) (c : p1Conf3) (z : S2) (ε : ℝ) (u : sphere3.S → S2)
  (ρ : (Fin 10 → ℝ) → ℝ) (m : ℝ)

/-- The factor of the coefficient after `χ(p)`. -/
def p1g35Gt (k : Fin (Module.finrank ℝ E2)) (P : P1tsPS) : ℝ :=
  ρ (p1tsLamOf P) * (p1nsRK (‖p1g35K l κ₀ z ε P‖ ^ 2) * (p1nsSig m (p1g35In l κ₀ c z ε u P) *
    crd k (p1g6T (u z) (p1g35Xu z ε u P, ((p1g35T l κ₀ c z ε P : S2) : E3)))))

/-- **The coefficient** in the disc of centre `z` and scale `ε`, for the centre `u`. -/
def p1g35G (k : Fin (Module.finrank ℝ E2)) (P : P1tsPS) : ℝ :=
  chiP (p1tsPtOf P) * p1g35Gt l κ₀ c z ε u ρ m k P

lemma p1g35G_zero (k : Fin (Module.finrank ℝ E2)) : p1g35G l κ₀ c z ε u ρ m k 0 = 0 := by
  rw [p1g35G, map_zero, chiP_zero, zero_mul]

variable {l κ₀ c z ε u ρ m}

/-- The open set where `u(y)` lies in the chart at `u(z)`. -/
def p1g35O (z : S2) (ε : ℝ) (u : sphere3.S → S2) : Set P1tsPS :=
  {P | u (p1g35Y z ε P) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source}

lemma isOpen_p1g35O (hu : Continuous u) : IsOpen (p1g35O z ε u) :=
  (isOpen_extChartAt_source (u z)).preimage (hu.comp (contMDiff_p1g35Y z ε).continuous)

lemma contDiffAt_p1g35Xu (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {P : P1tsPS}
    (hP : P ∈ p1g35O z ε u) : ContDiffAt ℝ ∞ (p1g35Xu z ε u) P := by
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (u z)) (u (p1g35Y z ε P)) :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hP)
  have h3 := h2.comp _ (hu (p1g35Y z ε P))
  exact (h3.comp P (contMDiff_p1g35Y z ε P)).contDiffAt

/-- **The factor after `χ(p)` is `C^∞` on `p1g35O`.** -/
theorem contDiffOn_p1g35Gt (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1g35LamU l κ₀) (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiffOn ℝ ∞ (p1g35Gt l κ₀ c z ε u ρ m k) (p1g35O z ε u) := by
  intro P hPO
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h1 : p1tsLamOf P ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ts_eventually_zero p1tsLamOf.continuous.continuousAt h1 _
  have hU := hρs h1
  have hW := contMDiff_p1g35W κ₀ z ε P
  have hK := (contMDiffAt_p1g35KE l (w := p1g35W κ₀ z ε P) hU.1 hU.2).comp P hW
  have hKc : ContinuousAt (fun P => ‖p1g35K l κ₀ z ε P‖ ^ 2) P := (hK.continuousAt.norm).pow 2
  by_cases h2 : ‖p1g35K l κ₀ z ε P‖ ^ 2 ∈ tsupport p1nsRK
  swap
  · have e := p1ts_eventually_zero hKc h2 (fun P => p1nsSig m (p1g35In l κ₀ c z ε u P) *
      crd k (p1g6T (u z) (p1g35Xu z ε u P, ((p1g35T l κ₀ c z ε P : S2) : E3))))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1g35Gt]
    rw [show p1nsRK (‖p1g35K l κ₀ z ε P'‖ ^ 2) * _ = 0 from hP', mul_zero]
  have hK0 : p1g35KE l (p1g35W κ₀ z ε P) ≠ 0 := by
    intro h0
    have := tsupport_p1nsRK h2
    rw [show p1g35K l κ₀ z ε P = 0 from h0, norm_zero] at this
    norm_num at this
  have hT := (contMDiffAt_p1g35Tg l c (w := p1g35W κ₀ z ε P) hU.1 hU.2 hK0).comp P hW
  have hTc : ContDiffAt ℝ ∞ (fun P => ((p1g35T l κ₀ c z ε P : S2) : E3)) P :=
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp P hT).contDiffAt
  have hX := contDiffAt_p1g35Xu hu hPO
  have hIn : ContDiffAt ℝ ∞ (p1g35In l κ₀ c z ε u) P :=
    ((contDiff_s2Inc (u z)).contDiffAt.comp P hX).inner ℝ hTc
  by_cases h3 : p1g35In l κ₀ c z ε u P ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ts_eventually_zero hIn.continuousAt h3
      (fun P => crd k (p1g6T (u z) (p1g35Xu z ε u P, ((p1g35T l κ₀ c z ε P : S2) : E3))))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1g35Gt, show p1nsSig m (p1g35In l κ₀ c z ε u P') * _ = 0 from hP', mul_zero, mul_zero]
  have hI0 : p1g35In l κ₀ c z ε u P ≠ 0 := (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hT6 : ContDiffAt ℝ ∞ (p1g6T (u z))
      (p1g35Xu z ε u P, ((p1g35T l κ₀ c z ε P : S2) : E3)) :=
    contDiffAt_p1g6T (u z) hI0
  have hO : ContDiffAt ℝ ∞
      (fun P => p1g6T (u z) (p1g35Xu z ε u P, ((p1g35T l κ₀ c z ε P : S2) : E3))) P :=
    hT6.comp (f := fun P => (p1g35Xu z ε u P, ((p1g35T l κ₀ c z ε P : S2) : E3))) P
      (hX.prodMk hTc)
  have hρP : ContDiffAt ℝ ∞ (fun P => ρ (p1tsLamOf P)) P :=
    (hρ.comp p1tsLamOf.contDiff).contDiffAt
  have hKP : ContDiffAt ℝ ∞ (fun P => p1nsRK (‖p1g35K l κ₀ z ε P‖ ^ 2)) P :=
    contDiff_p1nsRK.contDiffAt.comp P ((contMDiffAt_iff_contDiffAt.1 hK).norm_sq ℝ)
  have hIP : ContDiffAt ℝ ∞ (fun P => p1nsSig m (p1g35In l κ₀ c z ε u P)) P :=
    (contDiff_p1nsSig m).contDiffAt.comp P hIn
  exact hρP.mul (hKP.mul (hIP.mul ((crdL k).contDiff.contDiffAt.comp P hO)))

/-- **The coefficient is `C^∞`** when the discs of `z` lie in the chart of `S²` at `u(z)`, for a
smooth `ρ` supported in `p1g35LamU` and `m > 0`. -/
theorem contDiff_p1g35G (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1g35LamU l κ₀) (hm : 0 < m)
    (hD : ∀ p ∈ KP, u (sphere3.discPt z ε p) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1g35G l κ₀ c z ε u ρ m k) :=
  s2_contDiff_mul_of_closed (K := p1tsPtOf ⁻¹' KP) (contDiff_chiP.comp p1tsPtOf.contDiff)
    (fun P hP => chiP_eq_zero hP) (isClosed_KP.preimage p1tsPtOf.continuous)
    (isOpen_p1g35O hu.continuous) (fun P hP => hD _ hP) (contDiffOn_p1g35Gt hu hρ hρs hm k)

/-- **The coefficients for the centre `u`** on an atlas of `sphere3` whose discs lie in the charts
for `u`, as a `P1nsCoef` with `d = 10`. -/
def p1g35Coef (l κ₀ : ℂ) (c : p1Conf3) {u : sphere3.S → S2}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (As : SectionAtlas (E := E2) sphere3 ncMU)
    (hD : DiscsInChartsAt u As) (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g35LamU l κ₀)
    (hm : 0 < m) : P1nsCoef As 10 where
  g i k := p1g35G l κ₀ c (As.center i) (As.ε i) u ρ m k
  cd i k := contDiff_p1g35G hu hρ hρs hm (hD i) k
  g0 i k := p1g35G_zero l κ₀ c (As.center i) (As.ε i) u ρ m k

end Coef

end GWMemoir
