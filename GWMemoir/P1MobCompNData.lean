import GWMemoir.NTDense
import GWMemoir.NTTreeSB
import GWMemoir.AtlasIndSec
import GWMemoir.S2BlkCoef
import GWMemoir.LinearCRNodesOpNeck
import GWMemoir.P1MobComp
import GWMemoir.P1NDensOp

/-!
# Target composition on a tree chart: the geometric data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts whose objects are `M_c ∘ (standard object)`), §3.1 (pp. 66–68, the
sections along the centre), for a chart `C : NTChart T c` on a tree of spheres.

A pointwise nonlinear map of sections cannot be applied to the blocks of `H^{3,δ₀}_c(c*TS²)`
directly: a disc block holds `β · η` with a cut-off `β` that is not `1` near the boundary of the
disc, and a neck block holds `β(s)(η − c)` with `β(s) → 0` at the start of the neck.  This file
prepares the data of a partition of unity whose pieces are read where the cut-offs of the blocks
are bounded below, so that each piece of a pointwise map of `η` is a function of one block:

* `mcRho C i`: a partition `Σᵢ ρᵢ + Σⱼ χⱼ = 1` with `χⱼ = chiSN` the neck functions, `ρᵢ`
  supported in the disc `i` and vanishing on the necks for `s ≥ s₀ + 1` (`mcn_exists_rho`).
* `mcD C k i`, `mcDn C k j a`, `mcDd C j i a`: changes of charts from the disc `k` to the disc
  `i` on `pieceK ρᵢ`, from the disc `k` to the neck `j` on `KDn`, from the neck `j` to the disc
  `i` on `KDd`.
* `mcA C < 1/8`: every `discPtᵢ⁻¹(supp ρᵢ)` lies in `r² ≤ mcA C` (`mcA_spec`); the radial
  cut-offs `mcMu C` (`1` there, supported in `r² ≤ b₁`) and `mcKap C` (`1` on `r² ≤ b₁`,
  supported in `r² ≤ b₂ < 1/8`), and `mcKD C = κ / discCut`.
* On the necks: `mcLam = m₁/β` with `m₁ = 1` for `s ≥ 1/4`, `mcM` (`1` for `s ≥ 1/2`, `0` for
  `s ≤ 3/8`), `mcBX s₀ = β(s) χ(s + s₀)`, all multipliers on every `H^{3+n,δₙ}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The partition of unity -/

section Part

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **A partition of unity adapted to the necks**: `Σᵢ ρᵢ + Σⱼ χⱼ = 1`, `ρᵢ` supported in the
disc `i` and `0` on the necks for `s ≥ s₀ + 1`. -/
theorem mcn_exists_rho : ∃ ρ : Fin C.A.nd → C^∞⟮𝓘(ℝ, E2), T.X.S; 𝓘(ℝ), ℝ⟯,
    (∀ i, tsupport (ρ i) ⊆ discSet (C.A.center i) (C.A.ε i)) ∧
    (∀ y, ∑ i, ρ i y + ∑ j, chiSN (C.A.hol j) (C.A.s0 j) y = 1) ∧
    ∀ i j (p : ℝ × ℝ), C.A.s0 j + 1 ≤ p.1 → ρ i (T.X.polar (C.A.hol j) p) = 0 := by
  have H := C.hG
  have hT := T.chartsOnto
  set S : T.X.S → ℝ := fun y => ∑ j, chiSN (C.A.hol j) (C.A.s0 j) y with hSdef
  have hS : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ S :=
    contMDiff_finsetSum fun j _ => (NTGlue.chiSb H j).contMDiff
  have hC : tsupport (fun y => 1 - S y) ⊆ ⋃ i, discSet (C.A.center i) (C.A.ε i) :=
    (closure_minimal (NTGlue.support_sub_core H) (isClosed_coreSet hT)).trans
      (core_sub_discSet hT)
  obtain ⟨τ, hτ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) (isClosed_tsupport _)
    (fun i => discSet (C.A.center i) (C.A.ε i)) (fun i => isOpen_discSet _ _) hC
  have hm : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ fun y => (1 - S y) * τ i y := fun i =>
    (contMDiff_const.sub hS).mul (τ i).contMDiff
  refine ⟨fun i => ⟨fun y => (1 - S y) * τ i y, hm i⟩, fun i => ?_, fun y => ?_,
    fun i j p hp => ?_⟩
  · exact (tsupport_mul_subset_right (f := fun y => 1 - S y) (g := τ i)).trans (hτ i)
  · change ∑ i, (1 - S y) * τ i y + S y = 1
    by_cases hy : y ∈ tsupport (fun y => 1 - S y)
    · have h := τ.sum_eq_one hy
      rw [finsum_eq_sum_of_fintype] at h
      rw [← Finset.mul_sum, h, mul_one, sub_add_cancel]
    · have h0 : 1 - S y = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => 1 - S y) hy
      simp only [h0, zero_mul, Finset.sum_const_zero, zero_add]
      linarith
  · change (1 - S (T.X.polar (C.A.hol j) p)) * τ i (T.X.polar (C.A.hol j) p) = 0
    have e : S (T.X.polar (C.A.hol j) p) = 1 := by
      change ∑ j', chiSN (C.A.hol j') (C.A.s0 j') (T.X.polar (C.A.hol j) p) = 1
      rw [NTGlue.sum_chiSN_of_mem_cap H (NTGlue.polar_mem_ntCap H j (by linarith)),
        chiSN_polar (H.target j), chiN_one hp]
    rw [e, sub_self, zero_mul]

/-- The partition functions `ρᵢ` on the discs. -/
def mcRho : Fin C.A.nd → C^∞⟮𝓘(ℝ, E2), T.X.S; 𝓘(ℝ), ℝ⟯ := (mcn_exists_rho C).choose

lemma mcRho_supp (i : Fin C.A.nd) : tsupport (mcRho C i) ⊆ discSet (C.A.center i) (C.A.ε i) :=
  (mcn_exists_rho C).choose_spec.1 i

lemma mcRho_sum (y : T.X.S) :
    ∑ i, mcRho C i y + ∑ j, chiSN (C.A.hol j) (C.A.s0 j) y = 1 :=
  (mcn_exists_rho C).choose_spec.2.1 y

lemma mcRho_polar (i : Fin C.A.nd) (j : Fin C.A.nn) {p : ℝ × ℝ} (hp : C.A.s0 j + 1 ≤ p.1) :
    mcRho C i (T.X.polar (C.A.hol j) p) = 0 :=
  (mcn_exists_rho C).choose_spec.2.2 i j p hp

/-- `ρᵢ` vanishes at the nodal points. -/
lemma mcRho_node (i : Fin C.A.nd) (j : Fin C.A.nn) : mcRho C i (C.A.node j) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  obtain ⟨q, hq, hqe⟩ := nt_discSet_eq (C.A.ε_pos i).ne' (mcRho_supp C i h)
  obtain ⟨q', hq', hj⟩ := C.A.node_nodal j
  exact C.A.disc_avoid i q hq q' hq' (hqe ▸ hj)

/-- On the neck `j`, `s ≥ s₀`, the neck functions are `χⱼ(s)` and `0`. -/
lemma mcChi_polar (j j' : Fin C.A.nn) {p : ℝ × ℝ} (hp : C.A.s0 j ≤ p.1) :
    chiSN (C.A.hol j') (C.A.s0 j') (T.X.polar (C.A.hol j) p) =
      if j' = j then chiN (C.A.s0 j) p.1 else 0 :=
  NTGlue.chiSN_polar_cross C.hG j j' hp

lemma mcChi_node (j j' : Fin C.A.nn) :
    chiSN (C.A.hol j') (C.A.s0 j') (C.A.node j) = if j' = j then 1 else 0 := by
  split_ifs with h
  · subst h
    obtain ⟨hn, hn0, -⟩ := C.A.isHol j'
    rw [chiSN_of_mem hn, hn0, norm_zero, gN_eq_one (by norm_num; positivity)]
  · exact NTGlue.chiSN_eq_zero_of_mem_ntCap C.hG h (NTGlue.node_mem_ntCap j)

/-- `Σᵢ ρᵢ = 1 − χⱼ(s)` on the neck `j`, `s ≥ s₀`. -/
lemma mcRho_sum_polar (j : Fin C.A.nn) {p : ℝ × ℝ} (hp : C.A.s0 j ≤ p.1) :
    ∑ i, mcRho C i (T.X.polar (C.A.hol j) p) = 1 - chiN (C.A.s0 j) p.1 := by
  have h := mcRho_sum C (T.X.polar (C.A.hol j) p)
  rw [Finset.sum_congr rfl fun j' _ => mcChi_polar C j j' hp, Finset.sum_ite_eq'] at h
  simp only [Finset.mem_univ, if_true] at h
  linarith

end Part

/-! ## 2. The changes of charts -/

section Changes

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

lemma mcn_exists_D (k i : Fin C.A.nd) :
    ∃ D : ChartChange, D.K = pieceK (mcRho C i) (C.A.center k) (C.A.ε k) ∧
      ∀ p ∈ D.K, D.ψ p = dtrans (C.A.center k) (C.A.ε k) (C.A.center i) (C.A.ε i) p :=
  exists_chartChange T.chartsOnto (C.A.ε_pos k).ne' (C.A.ε_pos i).ne' (mcRho_supp C i)

/-- The change of charts from the disc `k` to the disc `i`, on `pieceK ρᵢ`. -/
def mcD (k i : Fin C.A.nd) : ChartChange := (mcn_exists_D C k i).choose

lemma mcD_K (k i : Fin C.A.nd) :
    (mcD C k i).K = pieceK (mcRho C i) (C.A.center k) (C.A.ε k) :=
  (mcn_exists_D C k i).choose_spec.1

lemma mcD_ψ (k i : Fin C.A.nd) {p : ℝ × ℝ} (hp : p ∈ (mcD C k i).K) :
    (mcD C k i).ψ p = dtrans (C.A.center k) (C.A.ε k) (C.A.center i) (C.A.ε i) p :=
  (mcn_exists_D C k i).choose_spec.2 p hp

/-- The change of charts from the disc `k` to the neck `j`, piece `a`, on `KDn`. -/
def mcDn (k : Fin C.A.nd) (j : Fin C.A.nn) (a : Fin 2) : ChartChange :=
  (NTGlue.exists_Dn C.hG T.chartsOnto k j a).choose

lemma mcDn_K (k : Fin C.A.nd) (j : Fin C.A.nn) (a : Fin 2) : (mcDn C k j a).K = KDn C.A k j a :=
  (NTGlue.exists_Dn C.hG T.chartsOnto k j a).choose_spec.1

lemma mcDn_ψ (k : Fin C.A.nd) (j : Fin C.A.nn) (a : Fin 2) {p : ℝ × ℝ}
    (hp : p ∈ (mcDn C k j a).K) : (mcDn C k j a).ψ p = fDn C.A k j a p :=
  (NTGlue.exists_Dn C.hG T.chartsOnto k j a).choose_spec.2 p hp

/-- The change of charts from the neck `j`, piece `a`, to the disc `i`, on `KDd`. -/
def mcDd (j : Fin C.A.nn) (i : Fin C.A.nd) (a : Fin 2) : ChartChange :=
  (NTGlue.exists_Dd C.hG T.chartsOnto j i a (mcRho_supp C i)).choose

lemma mcDd_K (j : Fin C.A.nn) (i : Fin C.A.nd) (a : Fin 2) :
    (mcDd C j i a).K = KDd C.A j a (mcRho C i) :=
  (NTGlue.exists_Dd C.hG T.chartsOnto j i a (mcRho_supp C i)).choose_spec.1

lemma mcDd_ψ (j : Fin C.A.nn) (i : Fin C.A.nd) (a : Fin 2) {y : ℝ × ℝ}
    (hy : y ∈ (mcDd C j i a).K) : (mcDd C j i a).ψ y = fDd C.A j i a y :=
  (NTGlue.exists_Dd C.hG T.chartsOnto j i a (mcRho_supp C i)).choose_spec.2 y hy

end Changes

/-! ## 3. Radial cut-offs on the discs -/

section Radial

/-- `r² = s² + (t − 1/2)²`. -/
def mcR2 (q : ℝ × ℝ) : ℝ := q.1 ^ 2 + (q.2 - 1 / 2) ^ 2

lemma continuous_mcR2 : Continuous mcR2 := by unfold mcR2; fun_prop

lemma contDiff_mcR2 : ContDiff ℝ ∞ mcR2 := by unfold mcR2; fun_prop

/-- The radial cut-off, `1` for `r² ≤ α`, `0` for `r² ≥ β`. -/
def mcRad (α β : ℝ) (q : ℝ × ℝ) : ℝ := Real.smoothTransition ((β - mcR2 q) / (β - α))

lemma contDiff_mcRad (α β : ℝ) : ContDiff ℝ ∞ (mcRad α β) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_mcR2).div_const _)

lemma mcRad_one {α β : ℝ} (hαβ : α < β) {q : ℝ × ℝ} (hq : mcR2 q ≤ α) : mcRad α β q = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

lemma mcRad_zero {α β : ℝ} (hαβ : α < β) {q : ℝ × ℝ} (hq : β ≤ mcR2 q) : mcRad α β q = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma mcRad_ne {α β : ℝ} (hαβ : α < β) {q : ℝ × ℝ} (hq : mcRad α β q ≠ 0) : mcR2 q < β := by
  by_contra h; exact hq (mcRad_zero hαβ (not_lt.1 h))

lemma tsupport_mcRad {α β : ℝ} (hαβ : α < β) : tsupport (mcRad α β) ⊆ {q | mcR2 q ≤ β} :=
  closure_minimal (fun _ hq => (mcRad_ne hαβ hq).le) (isClosed_le continuous_mcR2 continuous_const)

lemma mcRad_nonneg (α β : ℝ) (q : ℝ × ℝ) : 0 ≤ mcRad α β q := Real.smoothTransition.nonneg _

lemma mcRad_le_one (α β : ℝ) (q : ℝ × ℝ) : mcRad α β q ≤ 1 := Real.smoothTransition.le_one _

lemma mem_discD_of_r2 {q : ℝ × ℝ} (hq : mcR2 q < 1 / 8) : q ∈ discD := hq

lemma mem_KP_of_r2 {q : ℝ × ℝ} (hq : mcR2 q ≤ 3 / 16) : q ∈ KP := hq

lemma mem_closedDisc_of_r2 {q : ℝ × ℝ} (hq : mcR2 q ≤ 1 / 8) : q ∈ closedDisc := hq

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- A disc point lies in the support of `ρᵢ` only for `q` in the open disc. -/
lemma mc_mem_discD {i : Fin C.A.nd} {q : ℝ × ℝ}
    (hq : T.X.discPt (C.A.center i) (C.A.ε i) q ∈ discSet (C.A.center i) (C.A.ε i)) :
    q ∈ discD := by
  have h := hq.2
  change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (T.X.discPt _ _ q)) ∈ discD at h
  rwa [extChartAt_discPt T.chartsOnto, placeInv_place _ (C.A.ε_pos i).ne'] at h

/-- **A common radius `< 1/8` for the supports of the `ρᵢ` read in their discs.** -/
theorem mcn_exists_rad : ∃ a < (1 : ℝ) / 8, ∀ i q,
    T.X.discPt (C.A.center i) (C.A.ε i) q ∈ tsupport (mcRho C i) → mcR2 q ≤ a := by
  set K : Set (ℝ × ℝ) := ⋃ i, T.X.discPt (C.A.center i) (C.A.ε i) ⁻¹' tsupport (mcRho C i)
  have hKD : K ⊆ discD := fun q hq => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    exact mc_mem_discD C (mcRho_supp C i hi)
  have hKc : IsCompact K := by
    refine isCompact_closedDisc.of_isClosed_subset ?_ (hKD.trans discD_sub_closedDisc)
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_tsupport _).preimage (continuous_discPt T.chartsOnto _ _)
  rcases K.eq_empty_or_nonempty with hK | hK
  · refine ⟨0, by norm_num, fun i q hq => ?_⟩
    have : q ∈ K := mem_iUnion.2 ⟨i, hq⟩
    rw [hK] at this; exact this.elim
  · obtain ⟨x, hx, hmax⟩ := hKc.exists_isMaxOn hK continuous_mcR2.continuousOn
    exact ⟨mcR2 x, hKD hx, fun i q hq => hmax (mem_iUnion.2 ⟨i, hq⟩)⟩

/-- The common radius. -/
def mcA : ℝ := (mcn_exists_rad C).choose

lemma mcA_lt : mcA C < 1 / 8 := (mcn_exists_rad C).choose_spec.1

lemma mcA_spec {i : Fin C.A.nd} {q : ℝ × ℝ}
    (hq : T.X.discPt (C.A.center i) (C.A.ε i) q ∈ tsupport (mcRho C i)) : mcR2 q ≤ mcA C :=
  (mcn_exists_rad C).choose_spec.2 i q hq

/-- The intermediate radii `b₁ < b₂ < 1/8`. -/
def mcB1 : ℝ := mcA C + (1 / 8 - mcA C) / 3

def mcB2 : ℝ := mcA C + 2 * (1 / 8 - mcA C) / 3

lemma mcA_lt_B1 : mcA C < mcB1 C := by unfold mcB1; linarith [mcA_lt C]

lemma mcB1_lt_B2 : mcB1 C < mcB2 C := by unfold mcB1 mcB2; linarith [mcA_lt C]

lemma mcB2_lt : mcB2 C < 1 / 8 := by unfold mcB2; linarith [mcA_lt C]

/-- `μ`: `1` on `r² ≤ a`, supported in `r² ≤ b₁`. -/
def mcMu : ℝ × ℝ → ℝ := mcRad (mcA C) (mcB1 C)

/-- `κ`: `1` on `r² ≤ b₁`, supported in `r² ≤ b₂`. -/
def mcKap : ℝ × ℝ → ℝ := mcRad (mcB1 C) (mcB2 C)

lemma contDiff_mcMu : ContDiff ℝ ∞ (mcMu C) := contDiff_mcRad _ _

lemma contDiff_mcKap : ContDiff ℝ ∞ (mcKap C) := contDiff_mcRad _ _

lemma mcMu_one {i : Fin C.A.nd} {q : ℝ × ℝ}
    (hq : T.X.discPt (C.A.center i) (C.A.ε i) q ∈ tsupport (mcRho C i)) : mcMu C q = 1 :=
  mcRad_one (mcA_lt_B1 C) (mcA_spec C hq)

lemma mcMu_r2 {q : ℝ × ℝ} (hq : mcMu C q ≠ 0) : mcR2 q < mcB1 C := mcRad_ne (mcA_lt_B1 C) hq

lemma mcKap_of_mu {q : ℝ × ℝ} (hq : mcMu C q ≠ 0) : mcKap C q = 1 :=
  mcRad_one (mcB1_lt_B2 C) (mcMu_r2 C hq).le

lemma mcKap_r2 {q : ℝ × ℝ} (hq : mcKap C q ≠ 0) : mcR2 q < mcB2 C :=
  mcRad_ne (mcB1_lt_B2 C) hq

lemma mcMu_discD {q : ℝ × ℝ} (hq : mcMu C q ≠ 0) : q ∈ discD :=
  (mcMu_r2 C hq).trans ((mcB1_lt_B2 C).trans (mcB2_lt C))

lemma mcKap_discD {q : ℝ × ℝ} (hq : mcKap C q ≠ 0) : q ∈ discD :=
  (mcKap_r2 C hq).trans (mcB2_lt C)

lemma tsupport_mcMu_KP : tsupport (mcMu C) ⊆ KP := fun q hq => by
  have h := tsupport_mcRad (mcA_lt_B1 C) hq
  have : mcR2 q ≤ 3 / 16 := by
    change mcR2 q ≤ mcB1 C at h; linarith [mcB1_lt_B2 C, mcB2_lt C]
  exact this

lemma tsupport_mcKap_sub : tsupport (mcKap C) ⊆ {q | mcR2 q ≤ mcB2 C} :=
  tsupport_mcRad (mcB1_lt_B2 C)

lemma tsupport_mcKap_KP : tsupport (mcKap C) ⊆ KP := fun q hq => by
  have h := tsupport_mcKap_sub C hq
  have : mcR2 q ≤ 3 / 16 := by change mcR2 q ≤ mcB2 C at h; linarith [mcB2_lt C]
  exact this

/-- `κ(0) = 0`: the origin of `ℝ²` lies outside the disc. -/
lemma mcKap_zero : mcKap C 0 = 0 :=
  mcRad_zero (mcB1_lt_B2 C) (by
    have : mcR2 (0 : ℝ × ℝ) = 1 / 4 := by simp [mcR2]; norm_num
    rw [this]; linarith [mcB2_lt C])

/-- `κ / discCut`. -/
def mcKD (q : ℝ × ℝ) : ℝ := mcKap C q / discCut q

lemma contDiff_mcKD : ContDiff ℝ ∞ (mcKD C) := by
  have hW : IsOpen (tsupport (mcKap C))ᶜ := (isClosed_tsupport _).isOpen_compl
  refine contDiff_of_open_cover isOpen_discD hW (fun q => ?_) (fun q hq => ?_) (fun q hq => ?_)
  · by_cases h : q ∈ tsupport (mcKap C)
    · left
      have h1 := tsupport_mcKap_sub C h
      exact lt_of_le_of_lt h1 (mcB2_lt C)
    · exact Or.inr h
  · exact ((contDiff_mcKap C).contDiffAt.div contDiff_discCut.contDiffAt
      (discCut_pos hq).ne').contDiffWithinAt
  · simp [mcKD, image_eq_zero_of_notMem_tsupport hq]

lemma tsupport_mcKD : tsupport (mcKD C) ⊆ KP := by
  refine (closure_mono fun q hq => ?_).trans (tsupport_mcKap_KP C)
  intro h; apply hq; simp [mcKD, h]

/-- `κ · (v / discCut) = κ v / discCut` where `κ ≠ 0`. -/
lemma mcKD_mul_discCut {q : ℝ × ℝ} (hq : mcKap C q ≠ 0) : mcKD C q * discCut q = mcKap C q := by
  rw [mcKD, div_mul_cancel₀ _ (discCut_pos (mcKap_discD C hq)).ne']

/-- The point coordinates `χ_P(q) q`, equal to `q` on the closed disc. -/
def mcPt (l : Fin 2) (q : ℝ × ℝ) : ℝ := chiP q * (if l = 0 then q.1 else q.2)

lemma contDiff_mcPt (l : Fin 2) : ContDiff ℝ ∞ (mcPt l) := by
  unfold mcPt
  split_ifs
  · exact contDiff_chiP.mul contDiff_fst
  · exact contDiff_chiP.mul contDiff_snd

lemma tsupport_mcPt (l : Fin 2) : tsupport (mcPt l) ⊆ KP :=
  (tsupport_mul_subset_left).trans tsupport_chiP

lemma mcPt_eq {q : ℝ × ℝ} (hq : q ∈ closedDisc) : (mcPt 0 q, mcPt 1 q) = q := by
  simp [mcPt, chiP_eq_one hq]

end Radial

/-! ## 4. Cut-offs on the necks -/

section NeckCut

/-- `m₁(s)`: `0` for `s ≤ 1/8`, `1` for `s ≥ 1/4`. -/
def mcM1 (s : ℝ) : ℝ := Real.smoothTransition (8 * s - 1)

/-- **`λ = m₁ / β`**, `β = smoothTransition` the cut-off of the neck blocks. -/
def mcLam (s : ℝ) : ℝ := mcM1 s / Real.smoothTransition s

/-- **`m`**: `0` for `s ≤ 3/8`, `1` for `s ≥ 1/2`. -/
def mcM (s : ℝ) : ℝ := Real.smoothTransition (8 * s - 3)

lemma contDiff_mcM1 : ContDiff ℝ ∞ mcM1 :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma contDiff_mcM : ContDiff ℝ ∞ mcM :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma mcM1_zero {s : ℝ} (hs : s ≤ 1 / 8) : mcM1 s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma mcM1_one {s : ℝ} (hs : 1 / 4 ≤ s) : mcM1 s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma mcM_zero {s : ℝ} (hs : s ≤ 3 / 8) : mcM s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma mcM_one {s : ℝ} (hs : 1 / 2 ≤ s) : mcM s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma mcM_pos {s : ℝ} (hs : mcM s ≠ 0) : 3 / 8 < s := by
  by_contra h; exact hs (mcM_zero (not_lt.1 h))

lemma contDiff_mcLam : ContDiff ℝ ∞ mcLam := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge 0 s with h | h
  · exact contDiff_mcM1.contDiffAt.div Real.smoothTransition.contDiff.contDiffAt
      (Real.smoothTransition.pos_of_pos h).ne'
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show s < 1 / 8 by linarith)] with x hx
    simp [mcLam, mcM1_zero (le_of_lt hx)]

lemma mcLam_one {s : ℝ} (hs : 1 ≤ s) : mcLam s = 1 := by
  rw [mcLam, mcM1_one (by linarith), Real.smoothTransition.one_of_one_le hs, div_one]

/-- `λ β = 1` on the support of `m`. -/
lemma mcLam_mul {s : ℝ} (hs : 3 / 8 < s) : mcLam s * Real.smoothTransition s = 1 := by
  rw [mcLam, mcM1_one (by linarith),
    one_div_mul_cancel (Real.smoothTransition.pos_of_pos (by linarith)).ne']

lemma mcLam_bound (s : ℝ) : |mcLam s| ≤ 1 / Real.smoothTransition (1 / 8) := by
  have hp : 0 < Real.smoothTransition (1 / 8) := Real.smoothTransition.pos_of_pos (by norm_num)
  rcases le_or_gt s (1 / 8) with h | h
  · rw [mcLam, mcM1_zero h, zero_div, abs_zero]; positivity
  · have hb : Real.smoothTransition (1 / 8) ≤ Real.smoothTransition s :=
      Real.smoothTransition.monotone h.le
    have hb0 : 0 < Real.smoothTransition s := hp.trans_le hb
    rw [mcLam, abs_div, abs_of_pos hb0, mcM1, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc Real.smoothTransition (8 * s - 1) / Real.smoothTransition s
        ≤ 1 / Real.smoothTransition s :=
          div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) hb0.le
      _ ≤ 1 / Real.smoothTransition (1 / 8) := one_div_le_one_div_of_le hp hb

/-- A function locally constant off a compact interval has a compactly supported derivative. -/
lemma mc_hasCompactSupport_deriv {f : ℝ → ℝ} {a b : ℝ} (ha : ∀ s < a, f s = 0)
    (hb : ∀ s > b, f s = 1) : HasCompactSupport (deriv f) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun s hs => ?_
  rcases lt_or_ge s a with h | h
  · have : f =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with x hx using ha x hx
    rw [this.deriv_eq, deriv_const]
  · have h' : b < s := by
      by_contra h''; exact hs ⟨h, not_lt.1 h''⟩
    have : f =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h'] with x hx using hb x hx
    rw [this.deriv_eq, deriv_const]

lemma mult_mcLam (n : ℕ) : Mult n mcLam :=
  Neck.mult_of_deriv contDiff_mcLam mcLam_bound
    (mc_hasCompactSupport_deriv (a := 1 / 8) (b := 1)
      (fun s hs => by simp [mcLam, mcM1_zero (le_of_lt hs)])
      (fun s hs => mcLam_one (le_of_lt hs))) n

lemma mult_mcM (n : ℕ) : Mult n mcM :=
  Neck.mult_of_deriv contDiff_mcM (C := 1)
    (fun s => by
      rw [mcM, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _)
    (mc_hasCompactSupport_deriv (a := 3 / 8) (b := 1 / 2)
      (fun s hs => mcM_zero (le_of_lt hs)) (fun s hs => mcM_one (le_of_lt hs))) n

/-- **`β(s) χ(s + s₀)`**, the neck function on the neck block. -/
def mcBX (s₀ s : ℝ) : ℝ := Real.smoothTransition s * chiN s₀ (s + s₀)

lemma contDiff_mcBX (s₀ : ℝ) : ContDiff ℝ ∞ (mcBX s₀) :=
  Real.smoothTransition.contDiff.mul ((contDiff_chiN s₀).comp (contDiff_id.add contDiff_const))

lemma chiN_nonneg (s₀ s : ℝ) : 0 ≤ chiN s₀ s := Real.smoothTransition.nonneg _

lemma chiN_le_one (s₀ s : ℝ) : chiN s₀ s ≤ 1 := Real.smoothTransition.le_one _

lemma mult_mcBX (s₀ : ℝ) (n : ℕ) : Mult n (mcBX s₀) :=
  Neck.mult_of_deriv (contDiff_mcBX s₀) (C := 1)
    (fun s => by
      rw [mcBX, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
        abs_of_nonneg (chiN_nonneg _ _)]
      exact mul_le_one₀ (Real.smoothTransition.le_one _) (chiN_nonneg _ _) (chiN_le_one _ _))
    (mc_hasCompactSupport_deriv (a := 0) (b := 1)
      (fun s hs => by rw [mcBX, Real.smoothTransition.zero_of_nonpos hs.le, zero_mul])
      (fun s hs => by
        rw [mcBX, Real.smoothTransition.one_of_one_le hs.le, chiN_one (by linarith), mul_one])) n

/-- Where `χ(s + s₀) ≠ 0`, `m(s) = 1`. -/
lemma mcM_of_chiN {s₀ s : ℝ} (h : chiN s₀ (s + s₀) ≠ 0) : mcM s = 1 :=
  mcM_one (by by_contra h'; exact h (chiN_zero (by linarith)))

/-- **The test function `β(s)(χ(s + s₀) − 1)`**, the constant part of the neck block of `χ η`. -/
def mcCst (s₀ : ℝ) (x : ℝ × ℝ) : ℝ := Real.smoothTransition x.1 * (chiN s₀ (x.1 + s₀) - 1)

lemma isTest_mcCst (s₀ : ℝ) : IsTest (mcCst s₀) where
  smooth := (Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (((contDiff_chiN s₀).comp (contDiff_fst.add contDiff_const)).sub contDiff_const)
  periodic _ _ := rfl
  bddSupp := ⟨2, fun s t hs => by
    simp only [mcCst]
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h] at hs
      rw [chiN_one (by linarith), sub_self, mul_zero]
    · rw [Real.smoothTransition.zero_of_nonpos h.le, zero_mul]⟩

end NeckCut

end GWMemoir
