import GWMemoir.P1BunZ2
import GWMemoir.P1BunZ3

/-!
# The zeros of the Cauchy–Riemann section on the ghost-bubble charts `N_{s,j}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116),
Propositions 4.7, 4.23 (pp. 102–118) and Theorem 1.12 (p. 9: the section `∂̄_J` vanishes exactly
at the holomorphic objects), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`.

On a family fitting a tree chart (`P1GBNFit`) whose ghost-bubble charts have radii
`rN s j ≤ p1bzRadF F` (`GWMemoir.p1bz_exists_cover`), the fields `hz0`, `hz1` of `P1GBNodal`
for the section `p1gb10g` hold at every point of every chart `N_{s,j}`, except the first one at
the points over `a ≠ 0` whose section `η` is not a smooth point:

* **`p1bz_zero_iff_ne`**: at every point `(a, η)` of `N_{s,j}` with `a ≠ 0` and `η` a smooth
  point, `p1gb10g` vanishes iff the object is holomorphic (no bound on `R(a)` beyond the chart:
  `GWMemoir.p1bz_zero_iff_regO`; `‖η‖ < rN s j ≤ p1bzRadF F`);
* **`p1bz_hz1`**: the field `hz1` at every point: a zero of the section is a smooth point
  (`GWMemoir.p1bz_eta_smooth_of_zero`), over `a = 0` `GWMemoir.p1bz_hz1_zero`;
* **`p1bz_hz0_of_smooth`**: the field `hz0` at every point over `a = 0`
  (`GWMemoir.p1bz_hz0_zero`) and at the smooth points over `a ≠ 0`;
* `P1BZHolSmooth F`: over `a ≠ 0`, a point whose object is holomorphic is a smooth point
  (elliptic regularity of the holomorphic glued maps on `N_{s,j}`);
  **`p1bz_zeros`**: `P1GBNZeros F` from `P1BZHolSmooth F`; `p1bz_holSmooth_nil`: it holds when
  there is no ghost-bubble chart.

`P1BZHolSmooth` is not proved here: over `a ≠ 0` the identification of the zeros uses the
regularity `P1NGlRegO` of `η` off the nodal points (`C^∞` readings of `η` in the necks and on
the ghost sphere), which `GWMemoir.ntg4_exists_p1NGlRegO` gives at the smooth points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section N

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (F : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

set_option hygiene false in
local notation "EU" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN

/-- `‖η‖ < rN s j` at the points of `N_{s,j}`. -/
lemma p1bz_norm_lt (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O) :
    ‖x.down.1.2‖ < D.rN s j := by
  have hyO : x.down.1 ∈ p1gb10O D s j := x.down.2
  exact ((mem_p1NO _ _ _ _ _ _ _ _ _).1 hyO).2.2

/-- **The zeros over `a ≠ 0` at the smooth points**: at every point `(a, η)` of `N_{s,j}` with
`a ≠ 0`, `η` a smooth point and `‖η‖ < p1bzRadF F`, the section `p1gb10g` vanishes iff the
object is holomorphic. -/
theorem p1bz_zero_iff_ne (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (ha0 : x.down.1.1 ≠ 0) (hsm : x.down.1.2 ∈ (EU).smooth) (hr : ‖x.down.1.2‖ < p1bzRadF F) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd = 0 ↔
      p1gb10g F In h322 s j x = 0 := by
  have hyO : x.down.1 ∈ p1gb10O D s j := x.down.2
  have ha : ‖x.down.1.1‖ < 1 / 2 :=
    saA1_half D.hG ((mem_p1NO _ _ _ _ _ _ _ _ _).1 hyO).1
  obtain ⟨⟨hpa, hproj⟩, hpr⟩ := (p1gb10_mem_iff F (D.rN s j) x.down.1).1 hyO
  have hpa' : ‖(p1gb10L F x.down.1).1‖ < ntSpA1 F.C := by
    have : ‖(p1gb10L F x.down.1).1‖ < p1b3A F.C := hpa
    rwa [p1gb9_p1b3A_eq] at this
  have hpr' : ‖(p1gb10L F x.down.1).2‖ < D.rN s j := hpr
  have hpp : p1gb10L F x.down.1 ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc F.C) (ntA0 F.C)
      {x | ‖x‖ < ntPtdRad F.C ntNodeDiscs_centre2} :=
    ⟨hpa'.trans_le (p1gb9_ntSpA1_le_ntA0 F.C),
      hpr'.trans_le ((F.hrR s j).trans (ntIdxRad_le F.C ntNodeDiscs_centre2))⟩
  have hp2s : (p1gb10L F x.down.1).2 ∈ (ntEuSc F.C).smooth :=
    (p1gt_mem_smooth (p1gb10ι F)).1 hsm
  have hnorm : ‖(p1gb10L F x.down.1).2‖ < p1bzRadF F := by
    change ‖p1gb10ι F 0 x.down.1.2‖ < _
    rw [p1bz_norm]; exact hr
  obtain ⟨H, -, hreg⟩ := p1bzRad_spec F.C F.hL F.hs0 hnorm
  have key := p1bz_zero_iff_regO F.C ntNodeDiscs_centre2 F.hL F.hs0 (p1gb10_capBall F)
    (p1gb10L F x.down.1) hpp hpa' hproj ha0 ha H (hreg hp2s) s (D.cN s j)
  rw [p1gb13_obj_dbar_iff F In h322 s j x ha0 ha, p1gb13_g_eq_zero_iff]
  exact key

variable {F} in
/-- **The field `hz1` at every point of `N_{s,j}`**, for radii `rN s j ≤ p1bzRadF F`. -/
theorem p1bz_hz1 (hrN : ∀ s j, D.rN s j ≤ p1bzRadF F) (s : Fin 3) (j : Fin nN)
    (x : (p1gbΨ D In h322 (.N s j)).O) (h : p1gb10g F In h322 s j x = 0)
    (hc : IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd)) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd = 0 := by
  have hr : ‖x.down.1.2‖ < p1bzRadF F := (p1bz_norm_lt In h322 s j x).trans_le (hrN s j)
  by_cases ha0 : x.down.1.1 = 0
  · exact p1bz_hz1_zero F In h322 s j x ha0 hr h hc
  · exact (p1bz_zero_iff_ne F In h322 s j x ha0
      (p1bz_eta_smooth_of_zero F In h322 s j x h) hr).2 h

variable {F} in
/-- **The field `hz0` over `a = 0` and at the smooth points over `a ≠ 0`**, for radii
`rN s j ≤ p1bzRadF F`. -/
theorem p1bz_hz0_of_smooth (hrN : ∀ s j, D.rN s j ≤ p1bzRadF F) (s : Fin 3) (j : Fin nN)
    (x : (p1gbΨ D In h322 (.N s j)).O) (hsm : x.down.1.1 ≠ 0 → x.down.1.2 ∈ (EU).smooth)
    (h : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd = 0) :
    p1gb10g F In h322 s j x = 0 := by
  have hr : ‖x.down.1.2‖ < p1bzRadF F := (p1bz_norm_lt In h322 s j x).trans_le (hrN s j)
  by_cases ha0 : x.down.1.1 = 0
  · exact p1bz_hz0_zero F In h322 s j x ha0 hr h
  · exact (p1bz_zero_iff_ne F In h322 s j x ha0 (hsm ha0) hr).1 h

/-- **Elliptic regularity of the holomorphic objects over `a ≠ 0`** on the ghost-bubble charts:
a point `(a, η)` of `N_{s,j}` with `a ≠ 0` whose object is holomorphic has `η` a smooth point of
`E_{u₀}`. -/
def P1BZHolSmooth : Prop :=
  ∀ (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O), x.down.1.1 ≠ 0 →
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd = 0 →
    x.down.1.2 ∈ (EU).smooth

variable {F} in
/-- **The zeros on the ghost-bubble charts**: for radii `rN s j ≤ p1bzRadF F` and under
`P1BZHolSmooth`, the fields `hz0`, `hz1` of `P1GBNodal` hold for `p1gb10g` on every
`N_{s,j}`. -/
theorem p1bz_zeros (hrN : ∀ s j, D.rN s j ≤ p1bzRadF F) (hreg : P1BZHolSmooth In h322) :
    P1GBNZeros F In h322 := fun s j x =>
  ⟨fun h => p1bz_hz0_of_smooth In h322 hrN s j x (fun ha0 => hreg s j x ha0 h) h,
    p1bz_hz1 In h322 hrN s j x⟩

end N

/-- **`P1BZHolSmooth` holds when there is no ghost-bubble chart.** -/
theorem p1bz_holSmooth_nil {nT nC : ℕ} {D : P1GData2 0 nT nC} (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) : P1BZHolSmooth In h322 :=
  fun _ j => j.elim0

/-- **The hypotheses of `p1bz_zeros` hold together** on a family with the smooth chart alone
(`GWMemoir.p1gb14_exists_fit`). -/
theorem p1bz_zeros_sat :
    ∃ (D : P1GData2 0 0 0) (F : P1GBNFit D) (In : P1G2TransIn D)
      (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)),
      (∀ s j, D.rN s j ≤ p1bzRadF F) ∧ P1BZHolSmooth In h322 := by
  obtain ⟨D, ⟨F⟩⟩ := p1gb14_exists_fit 0 0 0
  let In := p1g2_transIn_of_le D (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨D, F, In, p1g2_theorem_3_22_nil D In, fun _ j => j.elim0,
    p1bz_holSmooth_nil In _⟩

/-- **A covering family on which the zeros hold up to `P1BZHolSmooth`**: for every `nT`, the
family of `GWMemoir.p1bz_exists_cover`, with a fit `F` such that `P1GBNZeros F` holds for every
`In`, `h322` with `P1BZHolSmooth`. -/
theorem p1bz_exists_cover_zeros (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ F : P1GBNFit D, ∀ (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)),
        P1BZHolSmooth In h322 → P1GBNZeros F In h322 := by
  obtain ⟨nN, nC, D, h1, h2, h3, h4, F, hrN⟩ := p1bz_exists_cover nT
  exact ⟨nN, nC, D, h1, h2, h3, h4, F, fun In h322 hreg => p1bz_zeros In h322 hrN hreg⟩

end GWMemoir
