import GWMemoir.P1Inp8

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the nodal zeros with two equal values away
from the diagonal

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68: the
ghost-bubble charts), Lemmas 3.14–3.17 (target composition) and Theorem 1.12 (p. 9), for genus
`0`, three marked points, `Q = ℙ¹ = S²`.

`GWMemoir.p1int_N_local` reaches the pairs `(X, Y)` near `(c₀, c₂)` by holomorphic zeros of a
ghost-bubble chart `N_{s,j}` at the centre `c = c_{s,j}`.  The neighbourhood it gives depends only
on the tree chart `C` of the fit, on `c` and on the radius `r = r_{s,j}`: it is the set
`p1inuU C c r` of the pairs whose parameter `w = p1intHit c (X, Y)` has `‖w‖ < mmRad`,
`‖Φ(w, 0)‖ < r`, and hits `(X, Y)`.  So these sets can be chosen before the family of charts is
assembled, and a finite number of them covers the compact set `{d(X, Y) ≥ d₀}`.

## Main results

* `p1inuU`, **`p1inuU_mem_nhds`**: the set of pairs reached at the centre `c` with radius `r`, a
  neighbourhood of `(c₀, c₂)`;
* `p1inu_pt_of`, **`p1inu_N_of_mem`**: every pair of `p1inuU NF.C c_{s,j} r_{s,j}` is
  `p1cptNP s` of the marked values of a holomorphic zero `(N_{s,j}, (0, x))`;
* `p1inuSpr`, `p1inuSpr_NP`: the largest distance between two of the three values, equal to
  `d(X, Y)` for a configuration with values `X` once and `Y` twice;
* `P1InuFar`: every pair at distance at least `4 εN` lies in some `p1inuU` of every stratum;
* **`p1inu_exN_far`**: under `P1InuFar`, every configuration with exactly two equal values and
  spread at least `4 εN` is the triple of marked values of a zero.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The pairs reached at a centre -/

/-- **The pairs reached at the centre `c` with radius `r`** on the tree chart `C`: the parameter
`w = p1intHit c (X, Y)` has `‖w‖ < mmRad`, `‖Φ(w, 0)‖ < r`, `M_c(P₀(w)) = X`, `M_c(P₂(w)) = Y`. -/
def p1inuU (C : NTChart sphTree2 ntCentre2) (c : p1Conf3) (r : ℝ) : Set (S2 × S2) :=
  {XY | ‖p1intHit c XY‖ < mmRad C p1intFam ∧ ‖p1intZ C (p1intHit c XY)‖ < r ∧
    p1Mob c (p1intP0 (p1intHit c XY)) = XY.1 ∧ p1Mob c (p1intP2 (p1intHit c XY)) = XY.2}

/-- **`p1inuU C c r` is a neighbourhood of `(c₀, c₂)`** for `r > 0`. -/
theorem p1inuU_mem_nhds (C : NTChart sphTree2 ntCentre2) (c : p1Conf3) {r : ℝ} (hr : 0 < r) :
    p1inuU C c r ∈ 𝓝 (p1Pt c 0, p1Pt c 2) := by
  have h1 : ∀ᶠ w in 𝓝 (0 : Fin 4 → ℝ), ‖w‖ < mmRad C p1intFam :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by rw [norm_zero]; exact mmRad_pos C p1intFam)
  have h2 : ∀ᶠ w in 𝓝 (0 : Fin 4 → ℝ), ‖p1intZ C w‖ < r :=
    (continuous_norm.comp (continuous_p1intZ C)).continuousAt.eventually_lt continuousAt_const
      (by simp only [Function.comp_apply, p1intZ_zero, norm_zero]; exact hr)
  filter_upwards [(tendsto_p1intHit c).eventually (h1.and h2), p1intHit_spec c] with XY
    ⟨hw, hz⟩ ⟨e1, e2⟩
  exact ⟨hw, hz, e1, e2⟩

/-! ## 2. The zeros at the pairs reached -/

section DPt

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D)

/-- **A parameter `w` with `‖Φ(w, 0)‖ < r_{s,j}` gives a point `(0, x)` of `N_{s,j}` with
`η_x = ζ_w`.** -/
theorem p1inu_pt_of (s : Fin 3) (j : Fin nN) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad NF.C p1intFam)
    (hz : ‖p1intZ NF.C w‖ < D.rN s j) :
    ∃ y : (p1g2Psi D (.N s j)).O, y.down.1.1 = 0 ∧
      p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN y.down.1.2 = p1intζ w := by
  obtain ⟨x, hx, hn⟩ := p1int_exists_x NF hw
  have hmem : ((0 : ℂ), x) ∈ p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff (D.rN s j) :=
    (mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff).2
      ⟨by simpa using saA1_pos D.hG, p1NProj_zero _ _ _ _ _ _ _ _ x, by rw [hn]; exact hz⟩
  exact ⟨ULift.up ⟨((0 : ℂ), x), hmem⟩, rfl, hx⟩

end DPt

/-! ## 3. The spread of a configuration -/

/-- **The spread** of a configuration: the largest distance between two of its values. -/
def p1inuSpr (p : S2 × S2 × S2) : ℝ :=
  max (dist p.1 p.2.1) (max (dist p.1 p.2.2) (dist p.2.1 p.2.2))

/-- **For values `X` once and `Y` twice the spread is `d(X, Y)`.** -/
lemma p1inuSpr_NP {s : Fin 3} {p : S2 × S2 × S2} (h : (p1cptNP s p).2.2 = (p1cptNP s p).2.1) :
    p1inuSpr p = dist (p1cptNP s p).1 (p1cptNP s p).2.1 := by
  obtain ⟨a, b, c⟩ := p
  rcases p1cm_NP_cases s with hs | hs | hs <;> rw [hs] at h ⊢ <;> dsimp only at h ⊢ <;>
    subst h <;> simp only [p1inuSpr, dist_self, max_self, dist_comm] <;>
    first
    | exact max_eq_right dist_nonneg
    | exact max_eq_left (le_max_of_le_left dist_nonneg)
    | (rw [max_eq_left dist_nonneg]; exact max_eq_left le_rfl)
    | simp

/-! ## 4. The configurations far from the diagonal -/

section Far

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)

/-- **Every pair of `p1inuU NF.C c_{s,j} r_{s,j}` is `p1cptNP s` of the marked values of a
holomorphic zero `(N_{s,j}, (0, x))`.** -/
theorem p1inu_N_of_mem (NF : P1GBNFit D) (s : Fin 3) (j : Fin nN) {XY : S2 × S2}
    (h : XY ∈ p1inuU NF.C (D.cN s j) (D.rN s j)) :
    ∃ y : (p1g2Psi D (.N s j)).O, (⟨ULift.up (.N s j), y⟩ : (SA).Obj) ∈ ZS ∧
      y.down.1.1 = 0 ∧ p1cptNP s (EVc ⟨ULift.up (.N s j), y⟩) = (XY.1, XY.2, XY.2) := by
  obtain ⟨hw, hz, e1, e2⟩ := h
  obtain ⟨y, ha, hη⟩ := p1inu_pt_of NF s j hw hz
  obtain ⟨hz', hev⟩ := p1int_zero_obj D In h322 N hT k' δ' NF s j hw y ha hη
  exact ⟨y, hz', ha, by rw [hev, e1, e2]⟩

/-- **The ghost-bubble charts reach the pairs far from the diagonal**: every pair at distance at
least `4 εN` lies, for every stratum `s`, in the set `p1inuU` of some chart `N_{s,j}`. -/
def P1InuFar (NF : P1GBNFit D) : Prop :=
  ∀ X Y : S2, 4 * D.εN ≤ dist X Y → ∀ s : Fin 3, ∃ j : Fin nN,
    (X, Y) ∈ p1inuU NF.C (D.cN s j) (D.rN s j)

/-- **`exN` far from the diagonal**: under `P1InuFar`, every configuration with exactly two equal
values and spread at least `4 εN` is the triple of marked values of a zero (a holomorphic object
of a ghost-bubble chart over `a = 0`). -/
theorem p1inu_exN_far (NF : P1GBNFit D) (hF : P1InuFar D NF) {p : S2 × S2 × S2}
    (h1 : p ∉ p1Conf3) (h2 : ¬ P1cmDiag p) (hd : 4 * D.εN ≤ p1inuSpr p) :
    ∃ x ∈ ZS, EVc x = p := by
  obtain ⟨s, hq, -⟩ := p1cm_exists_stratum h1 h2
  rw [p1inuSpr_NP hq] at hd
  obtain ⟨j, hj⟩ := hF _ _ hd s
  obtain ⟨y, hy, -, hev⟩ := p1inu_N_of_mem D In h322 N hT k' δ' NF s j hj
  exact ⟨_, hy, p1cm_NP_injective s (hev.trans (Prod.ext rfl (Prod.ext rfl hq.symm)))⟩

end Far

end GWMemoir
