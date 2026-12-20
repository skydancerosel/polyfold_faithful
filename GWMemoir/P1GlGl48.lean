import GWMemoir.P1GlGl47

/-!
# The corner charts into the model at a smooth centre: the coefficients

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), Proposition 4.12 and Theorem 5.7 (pp. 107, 164–169: the composition with smooth
functions), for genus `0`, three marked points and `Q = S²`.

At a point `x = ((a₁, a₂), x')` of a corner chart `C_{s,j}` with `0 < |a₁|, |a₂| < 1/2`, the map
of the object read on `sphere3` is `y ↦ M_κ N(K)`,
`K = p1csKE a₁ Θ_C(a₂)(y) A_x(y) Z₁(y) Z₂(y)` (`p1cst_gl_eq_retr`, `GWMemoir.P1CSmTo3`, with the
inputs of `GWMemoir.P1CSmTo12`).  Over `a₁ = 0` or `a₂ = 0` the domain has a nodal pair, so a
point of `C_{s,j}` represented at a smooth centre has `a₁ ≠ 0` and `a₂ ≠ 0`
(**`p1g48_ne_of_rep`**).

In the model at a smooth centre `u : S² → S²` the object is the section
`y ↦ ex_{u(y)}⁻¹(M_κ N(K))`.  As `GWMemoir.P1GlGl35` does for the charts at `D₁₂₃`, this file
gives the coefficients of the composition operator of `GWMemoir.P1NSmTo5` (`d = 10` parameters
`(a₁, a₂, w)`, `GWMemoir.P1CSmTo12`) computing that section in the disc of centre `z`:
  `g_k(P) = χ(p) · ρ(λ) · ρ_K(|K|²) · σ_m(⟪u(y), T⟫) · e_k*(p1g6T (u z) (ψ_{u(z)}(u y), T))`,
with `y = ψ_z⁻¹(place(p))` and `T = M_κ N(K)` (`p1g48Tg`).  The values `w` at the marked points
carried by the parameters are not used.

* `p1g48KE τ (a₁, a₂, y, A, Z₁, Z₂) = p1csKE a₁ Θ_C(a₂)(y) A Z₁ Z₂`, `p1g48Tg = M_κ N(p1g48KE)`,
  **`contMDiffAt_p1g48Tg`**;
* `p1g48W`, `p1g48K`, `p1g48T`, `p1g48In`: the readings of a point of the coefficients;
  `p1g48LamU`: the parameters with `0 < |a₁|, |a₂| < 1/2`;
* **`contDiff_p1g48G`**: the coefficient is `C^∞` when the discs of `z` lie in the chart of `S²`
  at `u(z)`, for a smooth `ρ` supported in `p1g48LamU` and `m > 0`;
* `p1g48Coef`: the coefficients of all discs as a `P1nsCoef`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The parameters of a represented point -/

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **A point of `C_{s,j}` represented at a smooth centre has `a₁ ≠ 0` and `a₂ ≠ 0`.** -/
theorem p1g48_ne_of_rep (s : Fin 3) (j : Fin nC) (q : (p1g2Psi D (.C s j)).O) {C : P1ggCentre}
    {R : ℝ} {z : p1ggcO C.W R} (hr : p1ggcRep C R ((p1g2Psi D (.C s j)).obj q).1 z) :
    q.down.1.1.1 ≠ 0 ∧ q.down.1.1.2 ≠ 0 := by
  by_contra h
  rw [not_and_or, not_not, not_not] at h
  obtain ⟨-, φ, -⟩ := hr
  have hn := φ.nodes
  have hne : ((p1g2Psi D (.C s j)).obj q).1.dom.nodes.Nonempty := by
    change (p1CObjF (D.hRC s j) isCutoff_stdCutoff (p1cuPt q.down) (p1cdTau s)).dom.nodes.Nonempty
    exact p1cst_nodes_nonempty (D.hRC s j) isCutoff_stdCutoff (p1cdTau s) _ h
  exact (hne.image _).ne_empty hn

end Glob

/-! ## 2. The glued point -/

section Tg

variable (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3)

/-- The data `(a₁, a₂, y, A, Z₁, Z₂)`. -/
abbrev P1g48D := ℂ × ℂ × S2 × E3 × E2 × E2

/-- The model of `ℂ × ℂ × S² × ℝ³ × ℝ² × ℝ²`. -/
abbrev p1g48IM : ModelWithCorners ℝ (ℂ × ℂ × E2 × E3 × E2 × E2)
    (ModelProd ℂ (ModelProd ℂ (ModelProd E2 (ModelProd E3 (ModelProd E2 E2))))) :=
  𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))))

/-- The blended point `p1csKE a₁ Θ_C(a₂)(y) A Z₁ Z₂` at `w = (a₁, a₂, y, A, Z₁, Z₂)`. -/
def p1g48KE (w : P1g48D) : E3 :=
  p1csKE stdCutoff w.1 (p1csTh τ w.2.1 w.2.2.1) w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2

/-- **The glued point** `M_κ N(p1csKE a₁ Θ_C(a₂)(y) A Z₁ Z₂)` at `w = (a₁, a₂, y, A, Z₁, Z₂)`. -/
def p1g48Tg (w : P1g48D) : S2 := p1Mob κ (retr (p1g48KE τ w))

theorem contMDiffAt_p1g48KE {w : P1g48D} (ha₁ : w.1 ∈ t4kΛ) (ha₂ : w.2.1 ∈ t4kΛ) :
    ContMDiffAt p1g48IM 𝓘(ℝ, E3) ∞ (p1g48KE τ) w := by
  have h2 : ContMDiffAt p1g48IM 𝓘(ℝ, ℂ) ∞ (fun w : P1g48D => w.2.1) w :=
    contMDiffAt_fst.comp w contMDiffAt_snd
  have hy : ContMDiffAt p1g48IM 𝓘(ℝ, E2) ∞ (fun w : P1g48D => w.2.2.1) w :=
    contMDiffAt_fst.comp w (contMDiffAt_snd.comp w contMDiffAt_snd)
  have hA : ContMDiffAt p1g48IM 𝓘(ℝ, E3) ∞ (fun w : P1g48D => w.2.2.2.1) w :=
    contMDiffAt_fst.comp w (contMDiffAt_snd.comp w (contMDiffAt_snd.comp w contMDiffAt_snd))
  have hZ1 : ContMDiffAt p1g48IM 𝓘(ℝ, E2) ∞ (fun w : P1g48D => w.2.2.2.2.1) w :=
    contMDiffAt_fst.comp w (contMDiffAt_snd.comp w (contMDiffAt_snd.comp w
      (contMDiffAt_snd.comp w contMDiffAt_snd)))
  have hZ2 : ContMDiffAt p1g48IM 𝓘(ℝ, E2) ∞ (fun w : P1g48D => w.2.2.2.2.2) w :=
    contMDiffAt_snd.comp w (contMDiffAt_snd.comp w (contMDiffAt_snd.comp w
      (contMDiffAt_snd.comp w contMDiffAt_snd)))
  have hθ : ContMDiffAt p1g48IM 𝓘(ℝ, E2) ∞
      (fun w : P1g48D => p1Mob (p1csW τ w.2.1) w.2.2.1) w :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))
      (g := fun q : ℂ × S2 => p1Mob (p1csW τ q.1) q.2) (f := fun w : P1g48D => (w.2.1, w.2.2.1))
      w (contMDiffAt_p1csMobW τ ha₂ w.2.2.1) (h2.prodMk hy)
  have hin : ContMDiffAt p1g48IM (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod
      (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))))) ∞
      (fun w : P1g48D => (w.1, p1Mob (p1csW τ w.2.1) w.2.2.1, w.2.2.2.1, w.2.2.2.2.1,
        w.2.2.2.2.2)) w :=
    contMDiffAt_fst.prodMk (hθ.prodMk (hA.prodMk (hZ1.prodMk hZ2)))
  have hKE := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod
      (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))))
    (g := fun q : ℂ × S2 × E3 × E2 × E2 => p1csKE stdCutoff q.1 q.2.1 q.2.2.1 q.2.2.2.1
      q.2.2.2.2) w (contMDiffAt_p1csKE isCutoff_stdCutoff ha₁ _ _ _ _) hin
  exact hKE

/-- **The glued point is jointly `C^∞`** at `0 < |a₁|, |a₂| < 1/2`, where `p1csKE ≠ 0`. -/
theorem contMDiffAt_p1g48Tg {w : P1g48D} (ha₁ : w.1 ∈ t4kΛ) (ha₂ : w.2.1 ∈ t4kΛ)
    (hK : p1g48KE τ w ≠ 0) : ContMDiffAt p1g48IM 𝓘(ℝ, E2) ∞ (p1g48Tg τ κ) w :=
  ContMDiffAt.comp w ((contMDiff_p1Mob_left κ).contMDiffAt)
    (ContMDiffAt.comp w (ncM_contMDiffAt_retr hK) (contMDiffAt_p1g48KE τ ha₁ ha₂))

end Tg

/-! ## 3. The readings of a point of the coefficients -/

section Read

variable (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3) (z : S2) (ε : ℝ)

/-- **The point `(a₁, a₂, y, A, Z₁, Z₂)`** read from a point of the coefficients. -/
def p1g48W (P : P1tsPS) : P1g48D :=
  ((p1csEnc.symm (p1tsLamOf P)).1.1, (p1csEnc.symm (p1tsLamOf P)).1.2, p1g35Y z ε P,
    p1tsAOf P, p1tsZOf P, p1csZ2Of P)

lemma contMDiff_p1g48W : ContMDiff 𝓘(ℝ, P1tsPS) p1g48IM ∞ (p1g48W z ε) := fun P => by
  have hdec : ContDiff ℝ ∞ fun P : P1tsPS => p1csEnc.symm (p1tsLamOf P) :=
    p1csEnc.symm.contDiff.comp p1tsLamOf.contDiff
  have ha : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, ℂ) ∞
      (fun P : P1tsPS => (p1csEnc.symm (p1tsLamOf P)).1.1) P :=
    (contDiff_fst.comp (contDiff_fst.comp hdec)).contMDiff.contMDiffAt
  have hb : ContMDiffAt 𝓘(ℝ, P1tsPS) 𝓘(ℝ, ℂ) ∞
      (fun P : P1tsPS => (p1csEnc.symm (p1tsLamOf P)).1.2) P :=
    (contDiff_snd.comp (contDiff_fst.comp hdec)).contMDiff.contMDiffAt
  exact ha.prodMk (hb.prodMk ((contMDiff_p1g35Y z ε P).prodMk
    (p1tsAOf.contDiff.contMDiff.contMDiffAt.prodMk (p1tsZOf.contDiff.contMDiff.contMDiffAt.prodMk
      p1csZ2Of.contDiff.contMDiff.contMDiffAt))))

/-- The blended point `K` at a point of the coefficients. -/
abbrev p1g48K (P : P1tsPS) : E3 := p1g48KE τ (p1g48W z ε P)

/-- The glued point `T = M_κ N(K)` at a point of the coefficients. -/
abbrev p1g48T (P : P1tsPS) : S2 := p1g48Tg τ κ (p1g48W z ε P)

variable (u : sphere3.S → S2)

/-- The inner product `⟪u(y), T⟫`, read through the chart at `u(z)`. -/
def p1g48In (P : P1tsPS) : ℝ :=
  inner ℝ (s2Inc (u z) (p1g35Xu z ε u P)) ((p1g48T τ κ z ε P : S2) : E3)

/-- The parameters with `0 < |a₁|, |a₂| < 1/2`. -/
def p1g48LamU : Set (Fin 10 → ℝ) :=
  {L | (p1csEnc.symm L).1.1 ∈ t4kΛ ∧ (p1csEnc.symm L).1.2 ∈ t4kΛ}

lemma isOpen_p1g48LamU : IsOpen p1g48LamU := by
  have h0 : Continuous fun L : Fin 10 → ℝ => p1csEnc.symm L := p1csEnc.symm.continuous
  have h1 : Continuous fun L : Fin 10 → ℝ => (p1csEnc.symm L).1.1 :=
    continuous_fst.comp (continuous_fst.comp h0)
  have h2 : Continuous fun L : Fin 10 → ℝ => (p1csEnc.symm L).1.2 :=
    continuous_snd.comp (continuous_fst.comp h0)
  exact (isOpen_t4kΛ.preimage h1).inter (isOpen_t4kΛ.preimage h2)

end Read

/-! ## 4. The coefficients -/

section Coef

variable (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3) (z : S2) (ε : ℝ) (u : sphere3.S → S2)
  (ρ : (Fin 10 → ℝ) → ℝ) (m : ℝ)

/-- The factor of the coefficient after `χ(p)`. -/
def p1g48Gt (k : Fin (Module.finrank ℝ E2)) (P : P1tsPS) : ℝ :=
  ρ (p1tsLamOf P) * (p1nsRK (‖p1g48K τ z ε P‖ ^ 2) * (p1nsSig m (p1g48In τ κ z ε u P) *
    crd k (p1g6T (u z) (p1g35Xu z ε u P, ((p1g48T τ κ z ε P : S2) : E3)))))

/-- **The coefficient** in the disc of centre `z` and scale `ε`, for the centre `u`. -/
def p1g48G (k : Fin (Module.finrank ℝ E2)) (P : P1tsPS) : ℝ :=
  chiP (p1tsPtOf P) * p1g48Gt τ κ z ε u ρ m k P

lemma p1g48G_zero (k : Fin (Module.finrank ℝ E2)) : p1g48G τ κ z ε u ρ m k 0 = 0 := by
  rw [p1g48G, map_zero, chiP_zero, zero_mul]

variable {τ κ z ε u ρ m}

/-- **The factor after `χ(p)` is `C^∞` on `p1g35O`.** -/
theorem contDiffOn_p1g48Gt (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1g48LamU) (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiffOn ℝ ∞ (p1g48Gt τ κ z ε u ρ m k) (p1g35O z ε u) := by
  intro P hPO
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h1 : p1tsLamOf P ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ts_eventually_zero p1tsLamOf.continuous.continuousAt h1 _
  have hU := hρs h1
  have hW := contMDiff_p1g48W z ε P
  have hK := (contMDiffAt_p1g48KE τ (w := p1g48W z ε P) hU.1 hU.2).comp P hW
  have hKc : ContinuousAt (fun P => ‖p1g48K τ z ε P‖ ^ 2) P := (hK.continuousAt.norm).pow 2
  by_cases h2 : ‖p1g48K τ z ε P‖ ^ 2 ∈ tsupport p1nsRK
  swap
  · have e := p1ts_eventually_zero hKc h2 (fun P => p1nsSig m (p1g48In τ κ z ε u P) *
      crd k (p1g6T (u z) (p1g35Xu z ε u P, ((p1g48T τ κ z ε P : S2) : E3))))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1g48Gt]
    rw [show p1nsRK (‖p1g48K τ z ε P'‖ ^ 2) * _ = 0 from hP', mul_zero]
  have hK0 : p1g48KE τ (p1g48W z ε P) ≠ 0 := by
    intro h0
    have := tsupport_p1nsRK h2
    rw [show p1g48K τ z ε P = 0 from h0, norm_zero] at this
    norm_num at this
  have hT := (contMDiffAt_p1g48Tg τ κ (w := p1g48W z ε P) hU.1 hU.2 hK0).comp P hW
  have hTc : ContDiffAt ℝ ∞ (fun P => ((p1g48T τ κ z ε P : S2) : E3)) P :=
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp P hT).contDiffAt
  have hX := contDiffAt_p1g35Xu hu hPO
  have hIn : ContDiffAt ℝ ∞ (p1g48In τ κ z ε u) P :=
    ((contDiff_s2Inc (u z)).contDiffAt.comp P hX).inner ℝ hTc
  by_cases h3 : p1g48In τ κ z ε u P ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ts_eventually_zero hIn.continuousAt h3
      (fun P => crd k (p1g6T (u z) (p1g35Xu z ε u P, ((p1g48T τ κ z ε P : S2) : E3))))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1g48Gt, show p1nsSig m (p1g48In τ κ z ε u P') * _ = 0 from hP', mul_zero, mul_zero]
  have hI0 : p1g48In τ κ z ε u P ≠ 0 := (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hT6 : ContDiffAt ℝ ∞ (p1g6T (u z))
      (p1g35Xu z ε u P, ((p1g48T τ κ z ε P : S2) : E3)) :=
    contDiffAt_p1g6T (u z) hI0
  have hO : ContDiffAt ℝ ∞
      (fun P => p1g6T (u z) (p1g35Xu z ε u P, ((p1g48T τ κ z ε P : S2) : E3))) P :=
    hT6.comp (f := fun P => (p1g35Xu z ε u P, ((p1g48T τ κ z ε P : S2) : E3))) P
      (hX.prodMk hTc)
  have hρP : ContDiffAt ℝ ∞ (fun P => ρ (p1tsLamOf P)) P :=
    (hρ.comp p1tsLamOf.contDiff).contDiffAt
  have hKP : ContDiffAt ℝ ∞ (fun P => p1nsRK (‖p1g48K τ z ε P‖ ^ 2)) P :=
    contDiff_p1nsRK.contDiffAt.comp P ((contMDiffAt_iff_contDiffAt.1 hK).norm_sq ℝ)
  have hIP : ContDiffAt ℝ ∞ (fun P => p1nsSig m (p1g48In τ κ z ε u P)) P :=
    (contDiff_p1nsSig m).contDiffAt.comp P hIn
  exact hρP.mul (hKP.mul (hIP.mul ((crdL k).contDiff.contDiffAt.comp P hO)))

/-- **The coefficient is `C^∞`** when the discs of `z` lie in the chart of `S²` at `u(z)`, for a
smooth `ρ` supported in `p1g48LamU` and `m > 0`. -/
theorem contDiff_p1g48G (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1g48LamU) (hm : 0 < m)
    (hD : ∀ p ∈ KP, u (sphere3.discPt z ε p) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1g48G τ κ z ε u ρ m k) :=
  s2_contDiff_mul_of_closed (K := p1tsPtOf ⁻¹' KP) (contDiff_chiP.comp p1tsPtOf.contDiff)
    (fun P hP => chiP_eq_zero hP) (isClosed_KP.preimage p1tsPtOf.continuous)
    (isOpen_p1g35O hu.continuous) (fun P hP => hD _ hP) (contDiffOn_p1g48Gt hu hρ hρs hm k)

/-- **The coefficients for the centre `u`** on an atlas of `sphere3` whose discs lie in the charts
for `u`, as a `P1nsCoef` with `d = 10`. -/
def p1g48Coef (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3) {u : sphere3.S → S2}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (As : SectionAtlas (E := E2) sphere3 ncMU)
    (hD : DiscsInChartsAt u As) (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g48LamU)
    (hm : 0 < m) : P1nsCoef As 10 where
  g i k := p1g48G τ κ (As.center i) (As.ε i) u ρ m k
  cd i k := contDiff_p1g48G hu hρ hρs hm (hD i) k
  g0 i k := p1g48G_zero τ κ (As.center i) (As.ε i) u ρ m k

end Coef

end GWMemoir
