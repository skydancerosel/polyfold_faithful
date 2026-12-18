import GWMemoir.P1MobComp
import GWMemoir.P1NLocAdd
import GWMemoir.P1Mob
import GWMemoir.S2MapChart

/-!
# Target composition by Möbius maps on the neck blocks of the chart at a ghost bubble

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts whose objects are `M_c ∘ (standard object)`), Prop 4.12 and Thm 5.7.

A smooth family `g_w : S² → S²`, `w ∈ ℝᵈ`, with `g_0 = id` (`P1McFam`) is read in the chart `φ` of
`S²` at `e₂`: `Gᶜ(w, x) = φ(g_w(φ⁻¹ x))` (`p1mcRd`), `C^∞` on the open set `p1mcO` where
`g_w(φ⁻¹ x)` stays in the chart domain, which contains `{0} × ℝ²`.  A bump function at `(0, 0)`
extends it to a `C^∞` map `G` on all of `ℝᵈ × ℝ²` (`p1mcExt`) with `G(0, ·) = id` and `G = Gᶜ` on
the ball `p1mcB` around `(0, 0)`.  With this `G`, the neck map of `GWMemoir.P1MobComp` is sc-smooth
in `(w, (c, r), U)` and the identity at `w = 0` (`p1mcFam_isScSmooth`, `p1mcFam_zero`), and it is
the reading of `M_{g_w} ∘ exp` in the local addition `p1NLoc`: on the cap where `p1NLoc` is affine
in `φ` (`p1NLoc_chart`), `exp_x(Γ⁻¹(G(w, φx + Γv) − φx)) = g_w(exp_x v)` whenever
`(w, φx + Γv) ∈ p1mcB` (**`p1mc_ex`**).

The Möbius maps `M_{P(w)}` of a smooth path `P` in `Conf₃` with `P(0) = (e₀, e₁, e₂)` form such a
family (`p1mcMob`); the transition `M_{c′}⁻¹ M_c` near the stabilizer is of this form.

What this file does not contain: the passage from the neck coordinates to the whole section space
`p1NEu` of the N chart.  A block of that space holds `β·η` on the neck rather than `η` wherever the
cut-off `β` lies strictly between `0` and `1`; a nonlinear pointwise map on blocks then needs a
reconstruction of `η` from its blocks, which exists for surfaces without nodes (`recOp`, from
`GlueData`) and is not available for the nodal domain `twoSpheres` with a neck.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Families of maps of `S²` and their chart reading -/

/-- **A smooth family of maps of `S²` that is the identity at `w = 0`.** -/
structure P1McFam (d : ℕ) where
  /-- The family `(w, y) ↦ g_w(y)`. -/
  g : (Fin d → ℝ) × S2 → S2
  smooth : ContMDiff (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ g
  zero : ∀ y, g (0, y) = y

section Family

variable {d : ℕ} (F : P1McFam d)

/-- The chart `φ` of `S²` at `e₂`. -/
abbrev p1mcφ : PartialEquiv S2 E2 := extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- **The chart reading** `Gᶜ(w, x) = φ(g_w(φ⁻¹ x))`. -/
def p1mcRd (q : (Fin d → ℝ) × E2) : E2 := p1mcφ (F.g (q.1, p1mcφ.symm q.2))

/-- Where `g_w(φ⁻¹ x)` lies in the chart domain. -/
def p1mcO : Set ((Fin d → ℝ) × E2) := {q | F.g (q.1, p1mcφ.symm q.2) ∈ p1mcφ.source}

lemma contMDiff_p1mcIn :
    ContMDiff 𝓘(ℝ, (Fin d → ℝ) × E2) 𝓘(ℝ, E2) ∞
      fun q : (Fin d → ℝ) × E2 => F.g (q.1, p1mcφ.symm q.2) :=
  F.smooth.comp ((contDiff_fst.contMDiff).prodMk
    ((contMDiff_s2_symm (pt 2 : S2)).comp contDiff_snd.contMDiff))

lemma isOpen_p1mcO : IsOpen (p1mcO F) :=
  (contMDiff_p1mcIn F).continuous.isOpen_preimage _ (isOpen_extChartAt_source _)

lemma zero_mem_p1mcO (x : E2) : ((0 : Fin d → ℝ), x) ∈ p1mcO F := by
  change F.g (0, p1mcφ.symm x) ∈ p1mcφ.source
  rw [F.zero]
  exact s2_symm_mem_source _ x

lemma contDiffOn_p1mcRd : ContDiffOn ℝ ∞ (p1mcRd F) (p1mcO F) := by
  have h : ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × E2) 𝓘(ℝ, E2) ∞ (p1mcRd F) (p1mcO F) :=
    (contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2))).comp
      (contMDiff_p1mcIn F).contMDiffOn fun q hq => by
        rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hq
  exact contMDiffOn_iff_contDiffOn.1 h

/-- At `w = 0` the chart reading is the identity. -/
lemma p1mcRd_zero (x : E2) : p1mcRd F (0, x) = x := by
  rw [p1mcRd, F.zero]
  exact p1mcφ.right_inv (s2_mem_target _ x)

/-! ## 2. The extension to `ℝᵈ × ℝ²` -/

lemma p1mc_exists_ball : ∃ ε > 0, Metric.ball (0 : (Fin d → ℝ) × E2) ε ⊆ p1mcO F :=
  Metric.isOpen_iff.1 (isOpen_p1mcO F) 0 (zero_mem_p1mcO F 0)

/-- A radius `ε` with `ball (0, 0) ε ⊆ p1mcO`. -/
def p1mcEps : ℝ := Classical.choose (p1mc_exists_ball F)

lemma p1mcEps_pos : 0 < p1mcEps F := (Classical.choose_spec (p1mc_exists_ball F)).1

lemma p1mcEps_ball : Metric.ball (0 : (Fin d → ℝ) × E2) (p1mcEps F) ⊆ p1mcO F :=
  (Classical.choose_spec (p1mc_exists_ball F)).2

/-- The bump function at `(0, 0)`: `1` on the closed ball of radius `ε/4`, `0` off the ball of
radius `ε/2`. -/
def p1mcψ : ContDiffBump (0 : (Fin d → ℝ) × E2) :=
  ⟨p1mcEps F / 4, p1mcEps F / 2, by linarith [p1mcEps_pos F], by linarith [p1mcEps_pos F]⟩

/-- **The extension** `G(q) = x + ψ(q)·(Gᶜ(q) − x)`, `q = (w, x)`. -/
def p1mcExt (q : (Fin d → ℝ) × E2) : E2 := q.2 + p1mcψ F q • (p1mcRd F q - q.2)

/-- The ball on which `G = Gᶜ`. -/
def p1mcB : Set ((Fin d → ℝ) × E2) := Metric.closedBall 0 (p1mcEps F / 4)

lemma p1mc_contDiff_smul_of_closed {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c : Y → ℝ} {f : Y → E2} {K U : Set Y} (hc : ContDiff ℝ ∞ c) (hcK : ∀ y ∉ K, c y = 0)
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ fun y => c y • f y := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ U
  · exact hc.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hy))
  · have hyK : y ∉ K := fun h => hy (hKU h)
    have hev : (fun _ => (0 : E2)) =ᶠ[𝓝 y] fun y => c y • f y := by
      filter_upwards [hK.isOpen_compl.mem_nhds hyK] with y' hy'
      rw [hcK y' hy', zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev.symm

/-- **The extension is `C^∞` on `ℝᵈ × ℝ²`.** -/
theorem contDiff_p1mcExt : ContDiff ℝ ∞ (p1mcExt F) := by
  refine contDiff_snd.add ?_
  refine p1mc_contDiff_smul_of_closed (K := Metric.closedBall 0 (p1mcEps F / 2))
    (p1mcψ F).contDiff (fun y hy => ?_) Metric.isClosed_closedBall (isOpen_p1mcO F) ?_
    ((contDiffOn_p1mcRd F).sub contDiff_snd.contDiffOn)
  · refine (p1mcψ F).zero_of_le_dist ?_
    rw [Metric.mem_closedBall, not_le] at hy
    exact hy.le
  · exact (Metric.closedBall_subset_ball (by linarith [p1mcEps_pos F])).trans (p1mcEps_ball F)

/-- **`G(0, ·) = id`.** -/
theorem p1mcExt_zero (x : E2) : p1mcExt F (0, x) = x := by
  simp only [p1mcExt, p1mcRd_zero, sub_self, smul_zero, add_zero]

/-- **`G = Gᶜ` on `p1mcB`.** -/
theorem p1mcExt_eq (q : (Fin d → ℝ) × E2) (hq : q ∈ p1mcB F) : p1mcExt F q = p1mcRd F q := by
  rw [p1mcExt, (p1mcψ F).one_of_mem_closedBall hq, one_smul, add_sub_cancel]

lemma p1mcB_sub : p1mcB F ⊆ p1mcO F :=
  (Metric.closedBall_subset_ball (by linarith [p1mcEps_pos F])).trans (p1mcEps_ball F)

/-! ## 3. The neck blocks -/

/-- **Target composition by the family, on a neck block, is sc-smooth in `(w, (c, r), U)`.** -/
theorem p1mcFam_isScSmooth (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    IsScSmooth (E := p1mcDom d δ h0 hmono) (F := p1mcNB δ h0 hmono) univ
      (p1mcNeck (contDiff_p1mcExt F) δ h0 hmono) :=
  p1mc_isScSmooth (contDiff_p1mcExt F) δ h0 hmono

/-- **At `w = 0` it is the identity on the neck block.** -/
theorem p1mcFam_zero (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (b : (p1mcNB δ h0 hmono) 0) (U : (p1mcNU δ h0 hmono) 0) :
    p1mcNeck (contDiff_p1mcExt F) δ h0 hmono ((0 : Fin d → ℝ), (b, U)) = b :=
  p1mcNeck_zero (contDiff_p1mcExt F) (p1mcExt_zero F) b U

/-! ## 4. The reading of `g_w ∘ exp` in the local addition `p1NLoc` -/

/-- **`G` reads `g_w ∘ exp` in the local addition.**  On the cap where `p1NLoc` is affine in `φ`,
with `Γ = tangentCoordChange x e₂ x` and `Γ⁻¹ = tangentCoordChange e₂ x x`:
`exp_x(Γ⁻¹(G(w, φx + Γv) − φx)) = g_w(exp_x v)` whenever `(w, φx + Γv) ∈ p1mcB`. -/
theorem p1mc_ex {x : S2} (hx : x ∈ p1mcφ.source) (hc : p1lCen x = ((pt 2 : S2) : E3))
    (w : Fin d → ℝ) (v : E2)
    (hq : (w, p1mcφ x + tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x v) ∈ p1mcB F) :
    p1NLoc.ex ⟨x, tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) x x
        (p1mcExt F (w, p1mcφ x + tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x v) - p1mcφ x)⟩ =
      F.g (w, p1NLoc.ex ⟨x, v⟩) := by
  rw [p1NLoc_chart hx hc, p1NLoc_chart hx hc, s2_tcc_inv' _ _ hx, add_sub_cancel,
    p1mcExt_eq F _ hq, p1mcRd]
  exact p1mcφ.left_inv (p1mcB_sub F hq)

/-- The hypotheses of `p1mc_ex` are satisfiable: at `x = e₂`, `w = 0`, `v = Γ⁻¹(−φ e₂)`. -/
theorem p1mc_ex_witness :
    (pt 2 : S2) ∈ p1mcφ.source ∧ p1lCen ((pt 2 : S2) : E3) = ((pt 2 : S2) : E3) ∧
      ((0 : Fin d → ℝ), p1mcφ (pt 2 : S2) + tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
        (pt 2 : S2) (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
          (-p1mcφ (pt 2 : S2)))) ∈ p1mcB F := by
  refine ⟨mem_extChartAt_source _, p1lCen_eq_pt ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  · rw [s2_tcc_inv' _ _ (mem_extChartAt_source _), add_neg_cancel]
    exact Metric.mem_closedBall_self (by linarith [p1mcEps_pos F])

end Family

/-! ## 5. The Möbius family -/

section Mob

variable {d : ℕ}

lemma p1mc_contMDiff_pair (P : (Fin d → ℝ) → p1Conf3) (hP : ContMDiff 𝓘(ℝ, Fin d → ℝ) p1I3 ∞ P) :
    ContMDiff (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : (Fin d → ℝ) × S2 => ((P q.1, q.2) : p1Conf3 × S2)) :=
  ContMDiff.prodMk (hP.comp contMDiff_fst) contMDiff_snd

lemma p1mc_contMDiff_mob (P : (Fin d → ℝ) → p1Conf3) (hP : ContMDiff 𝓘(ℝ, Fin d → ℝ) p1I3 ∞ P) :
    ContMDiff (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : (Fin d → ℝ) × S2 => p1Mob (P q.1) q.2) := by
  have h : ContMDiff (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        fun q : (Fin d → ℝ) × S2 => ((P q.1, q.2) : p1Conf3 × S2)) :=
    ContMDiff.comp (I' := p1I3.prod 𝓘(ℝ, E2)) contMDiff_p1Mob (p1mc_contMDiff_pair P hP)
  exact h

/-- **The Möbius family** `g_w = M_{P(w)}` of a smooth path `P` in `Conf₃` with
`P(0) = (e₀, e₁, e₂)`. -/
def p1mcMob (P : (Fin d → ℝ) → p1Conf3) (hP : ContMDiff 𝓘(ℝ, Fin d → ℝ) p1I3 ∞ P)
    (hP0 : P 0 = p1Std) : P1McFam d where
  g q := p1Mob (P q.1) q.2
  smooth := p1mc_contMDiff_mob P hP
  zero y := by simp only [hP0, p1Mob_std]

lemma p1mcMob_g (P : (Fin d → ℝ) → p1Conf3) (hP : ContMDiff 𝓘(ℝ, Fin d → ℝ) p1I3 ∞ P)
    (hP0 : P 0 = p1Std) (w : Fin d → ℝ) (y : S2) :
    (p1mcMob P hP hP0).g (w, y) = p1Mob (P w) y := rfl

/-- **Target composition by `M_{P(w)}` on a neck block is sc-smooth in `(w, (c, r), U)`**, the
identity at `w = 0`. -/
theorem p1mcMob_isScSmooth (P : (Fin d → ℝ) → p1Conf3) (hP : ContMDiff 𝓘(ℝ, Fin d → ℝ) p1I3 ∞ P)
    (hP0 : P 0 = p1Std) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    IsScSmooth (E := p1mcDom d δ h0 hmono) (F := p1mcNB δ h0 hmono) univ
        (p1mcNeck (contDiff_p1mcExt (p1mcMob P hP hP0)) δ h0 hmono) ∧
      ∀ b U, p1mcNeck (contDiff_p1mcExt (p1mcMob P hP hP0)) δ h0 hmono
        ((0 : Fin d → ℝ), (b, U)) = b :=
  ⟨p1mcFam_isScSmooth _ δ h0 hmono, fun b U => p1mcFam_zero _ δ h0 hmono b U⟩

/-- **Witness**: the constant path at the standard triple. -/
theorem p1mcMob_witness (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    IsScSmooth (E := p1mcDom d δ h0 hmono) (F := p1mcNB δ h0 hmono) univ
      (p1mcNeck (contDiff_p1mcExt (p1mcMob (fun _ => p1Std) contMDiff_const rfl)) δ h0 hmono) :=
  (p1mcMob_isScSmooth (fun _ => p1Std) contMDiff_const rfl δ h0 hmono).1

end Mob

end GWMemoir
