import SFT.VectorFields

/-!
# Stable Hamiltonian structures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.1.1: Definition 18.1 and
formula (37).

`Q` is a smooth manifold without boundary of dimension `2n - 1`, modelled on `E`.  The source asks `Q`
to be closed; compactness is a separate hypothesis here, used only where it is needed (the existence
of `ε` in Lemmas 18.3 and 18.5, `SFT/Symplectization.lean`).

## Main definitions and results

* `StableHamiltonian E Q n`: **Definition 18.1**, a pair `(λ, ω)` with `ω` closed of maximal rank,
  `λ ∧ ω^{n-1}` a volume form and `L_R λ = 0` for the Reeb vector field `R`.
* `StableHamiltonian.existsUnique_reeb`, `reeb`, `isSmoothField_reeb`: the Reeb vector field exists,
  is unique and smooth.
* `dlam_reeb`, `ker_om_le`: `i_R dλ = 0`, and `ker ω ⊂ ker dλ`, (37).
* `xi`: the hyperplane `ξ = ker λ`; `isCompl_reeb_xi`: `TQ = ℝR ⊕ ξ`; `om_nondeg_xi`: `ω` is
  symplectic on `ξ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Module
open scoped Manifold
open Polyfold Polyfold.ManifoldForm

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace SFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Definition 18.1 -/

/-- `λ ∧ ω^m` is a volume form: it does not vanish at any point. -/
def IsVolume (m : ℕ) (l : Form E Q 1) (w : Form E Q 2) : Prop :=
  ∀ q, lamOmPow m (oneL E (l q)).toLinearMap (twoLin (w q)) ≠ 0

variable (E Q) in
/-- **Definition 18.1**: a stable Hamiltonian structure `(λ, ω)` on a manifold `Q` of dimension
`2n - 1`: `λ` is a `1`-form and `ω` a closed `2`-form of maximal rank `2(n - 1)`, such that
`λ ∧ ω^{n-1}` is a volume form and the vector field `R` with `i_R λ = 1`, `i_R ω = 0` satisfies
`L_R λ = 0`.  (`existsUnique_reeb` below shows that there is exactly one such `R`.) -/
structure StableHamiltonian (n : ℕ) where
  /-- the `1`-form `λ` -/
  lam : Form E Q 1
  /-- the `2`-form `ω` -/
  om : Form E Q 2
  one_le : 1 ≤ n
  dim : finrank ℝ E = 2 * n - 1
  smooth_lam : IsSmoothForm lam
  smooth_om : IsSmoothForm om
  closed : dForm om = 0
  rank : ∀ q, finrank ℝ (LinearMap.range (twoLin (om q))) = 2 * (n - 1)
  volume : IsVolume (n - 1) lam om
  stable : ∀ R : VField E Q, (∀ q, IsReebVector (lam q) (om q) (R q)) →
    ∀ q v, lieDerivOne R lam q v = 0

/-! ### The Reeb vector field of a pair `(λ, ω)` -/

section Reeb

variable [FiniteDimensional ℝ E] {m : ℕ} {l : Form E Q 1} {w : Form E Q 2}

omit [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem existsUnique_reebAt (hE : finrank ℝ E = 2 * m + 1) (hv : IsVolume m l w)
    (hr : ∀ q, finrank ℝ (LinearMap.range (twoLin (w q))) = 2 * m) (q : Q) :
    ∃! R : E, IsReebVector (l q) (w q) R := by
  obtain ⟨R, ⟨h1, h2⟩, h3⟩ := existsUnique_reebVector hE (twoLin_swap (w q)) (hv q) (hr q)
  refine ⟨R, ⟨?_, fun v => ?_⟩, fun R' hR' => h3 R' ⟨?_, fun v => ?_⟩⟩
  · rw [← oneL_apply]; exact h1
  · rw [← twoLin_apply]; exact h2 v
  · exact (oneL_apply _ _).trans hR'.one
  · rw [twoLin_apply]; exact hR'.ker v

omit [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- `ω` is non-degenerate on `ker λ`. -/
theorem nondeg_of_isVolume (hE : finrank ℝ E = 2 * m + 1) (hv : IsVolume m l w) (q : Q) {R : E}
    (hR : IsReebVector (l q) (w q) R) :
    ∀ v, l q ![v] = 0 → (∀ u, l q ![u] = 0 → w q ![v, u] = 0) → v = 0 := by
  rw [← hR.injective_iff, injective_iff_map_eq_zero]
  intro v hv0
  have h1 : ∀ u, w q ![v, u] + l q ![v] * l q ![u] = 0 := fun u => by
    rw [← reebMap_apply, hv0]; rfl
  have h2 : l q ![v] = 0 := by simpa [hR.ker', hR.one] using h1 R
  refine eq_zero_of_lamOmPow_ne_zero hE (twoLin_swap (w q)) (hv q) ((oneL_apply _ _).trans h2)
    fun u => ?_
  rw [twoLin_apply]; simpa [h2] using h1 u

/-- **The Reeb vector field is smooth**: in a chart it is the solution of a linear system with
smooth invertible coefficients. -/
theorem isSmoothField_of_reeb (hE : finrank ℝ E = 2 * m + 1) (hl : IsSmoothForm l)
    (hw : IsSmoothForm w) (hv : IsVolume m l w) {R : VField E Q}
    (hR : ∀ q, IsReebVector (l q) (w q) (R q)) : IsSmoothField R := fun q y hy => by
  set p := (extChartAt 𝓘(ℝ, E) q).symm y with hpdef
  have hp : ∀ z ∈ (extChartAt 𝓘(ℝ, E) q).target,
      (extChartAt 𝓘(ℝ, E) q).symm z ∈ (chartAt E q).source := fun z hz => by
    rw [← extChartAt_source 𝓘(ℝ, E)]; exact (extChartAt 𝓘(ℝ, E) q).map_target hz
  have hchart : ∀ z ∈ (extChartAt 𝓘(ℝ, E) q).target,
      IsReebVector (formChart l q z) (formChart w q z) (fieldChart R q z) := fun z hz => by
    have := isReebVector_chart (hp z hz) (hR ((extChartAt 𝓘(ℝ, E) q).symm z))
    rwa [(extChartAt 𝓘(ℝ, E) q).right_inv hz] at this
  let B : E → E →L[ℝ] E →L[ℝ] ℝ := fun z => reebMap (formChart l q z) (formChart w q z)
  have hBinj : ∀ z ∈ (extChartAt 𝓘(ℝ, E) q).target, Injective (B z) := fun z hz => by
    refine (hchart z hz).injective_iff.2 fun v hv1 hv2 => ?_
    have hz' := (extChartAt 𝓘(ℝ, E) q).right_inv hz
    rw [← hz', chartForm_one_at l (hp z hz)] at hv1
    have := nondeg_of_isVolume hE hv _ (hR _) (frameAt q _ v) hv1 fun u hu => by
      have h3 := hv2 (coframeAt q ((extChartAt 𝓘(ℝ, E) q).symm z) u) (by
        rw [← hz', chartForm_one_at l (hp z hz), hz', frameAt_coframeAt (hp z hz)]; exact hu)
      rw [← hz', chartForm_two_at w (hp z hz), hz', frameAt_coframeAt (hp z hz)] at h3
      exact h3
    have h4 := coframeAt_frameAt (hp z hz) v
    rw [this, map_zero] at h4
    exact h4.symm
  have hdual : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) := by
    rw [(LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).symm.finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  have hBinv : ∀ z ∈ (extChartAt 𝓘(ℝ, E) q).target, (B z).IsInvertible := fun z hz =>
    ⟨(LinearEquiv.ofInjectiveOfFinrankEq (B z).toLinearMap (hBinj z hz)
      hdual).toContinuousLinearEquiv, by ext; rfl⟩
  have hBs : ContDiffAt ℝ ∞ B y := by
    have h1 := (oneL E).contDiff.contDiffAt.comp y (hl.contDiffAt q hy)
    have h2 := (twoL E).contDiff.contDiffAt.comp y (hw.contDiffAt q hy)
    exact h2.add (h1.smulRight h1)
  have hs : ContDiffAt ℝ ∞ (fun z => (B z).inverse (oneL E (formChart l q z))) y :=
    ((hBinv y hy).contDiffAt_map_inverse.comp y hBs).clm_apply
      ((oneL E).contDiff.contDiffAt.comp y (hl.contDiffAt q hy))
  refine (hs.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hy] with z hz
  rw [← (hchart z hz).reebMap_eq]
  exact ((hBinv z hz).inverse_apply_eq.2 rfl).symm

end Reeb

namespace StableHamiltonian

variable {n : ℕ} [FiniteDimensional ℝ E] (H : StableHamiltonian E Q n)

omit [FiniteDimensional ℝ E] in
include H in
theorem dim' : finrank ℝ E = 2 * (n - 1) + 1 := by have := H.one_le; have := H.dim; omega

/-- **The Reeb vector field exists and is unique** (Definition 18.1 (2)), at each point. -/
theorem existsUnique_reebAt (q : Q) : ∃! R : E, IsReebVector (H.lam q) (H.om q) R :=
  SFT.existsUnique_reebAt H.dim' H.volume H.rank q

/-- **The Reeb vector field exists and is unique** (Definition 18.1 (2)). -/
theorem existsUnique_reeb : ∃! R : VField E Q, ∀ q, IsReebVector (H.lam q) (H.om q) (R q) := by
  choose R hR using fun q => (H.existsUnique_reebAt q).exists
  exact ⟨R, hR, fun R' hR' => funext fun q => (H.existsUnique_reebAt q).unique (hR' q) (hR q)⟩

/-- **The Reeb vector field** `R` of `(λ, ω)`: `i_R λ = 1`, `i_R ω = 0`. -/
def reeb : VField E Q := H.existsUnique_reeb.exists.choose

theorem reeb_spec (q : Q) : IsReebVector (H.lam q) (H.om q) (H.reeb q) :=
  H.existsUnique_reeb.exists.choose_spec q

theorem lam_reeb (q : Q) : H.lam q ![H.reeb q] = 1 := (H.reeb_spec q).one

theorem om_reeb (q : Q) (v : E) : H.om q ![H.reeb q, v] = 0 := (H.reeb_spec q).ker v

/-- The Reeb vector field is smooth. -/
theorem isSmoothField_reeb : IsSmoothField H.reeb :=
  isSmoothField_of_reeb H.dim' H.smooth_lam H.smooth_om H.volume H.reeb_spec

/-- **`i_R dλ = 0`**: by Cartan's formula `0 = L_R λ = d(i_R λ) + i_R dλ = i_R dλ`. -/
theorem dlam_reeb (q : Q) (v : E) : dForm H.lam q ![H.reeb q, v] = 0 := by
  have h1 := H.stable H.reeb H.reeb_spec q v
  rw [lieDerivOne_eq H.isSmoothField_reeb H.smooth_lam] at h1
  have h2 : (fun p => H.lam p ![H.reeb p]) = fun _ => (1 : ℝ) := funext H.lam_reeb
  have h3 : dfun 𝓘(ℝ, E) (fun _ : Q => (1 : ℝ)) q v = 0 :=
    congrArg (fun L : E →L[ℝ] ℝ => L v) (mfderiv_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)))
  rw [h2, h3, zero_add] at h1
  exact h1

theorem dlam_reeb' (q : Q) (v : E) : dForm H.lam q ![v, H.reeb q] = 0 := by
  rw [two_swap, H.dlam_reeb, neg_zero]

theorem om_reeb' (q : Q) (v : E) : H.om q ![v, H.reeb q] = 0 := (H.reeb_spec q).ker' v

/-! ### The hyperplane bundle `ξ = ker λ` -/

omit [FiniteDimensional ℝ E] in
/-- **The hyperplane** `ξ_q = ker λ_q ⊂ T_qQ`. -/
def xi (q : Q) : Submodule ℝ E := LinearMap.ker (oneL E (H.lam q)).toLinearMap

omit [FiniteDimensional ℝ E] in
theorem mem_xi {q : Q} {v : E} : v ∈ H.xi q ↔ H.lam q ![v] = 0 := by
  rw [← oneL_apply]; exact LinearMap.mem_ker

omit [FiniteDimensional ℝ E] in
theorem lam_add (q : Q) (u v : E) : H.lam q ![u + v] = H.lam q ![u] + H.lam q ![v] := by
  simp only [← oneL_apply, map_add]

omit [FiniteDimensional ℝ E] in
theorem lam_smul (q : Q) (c : ℝ) (v : E) : H.lam q ![c • v] = c * H.lam q ![v] := by
  simp only [← oneL_apply, map_smul, smul_eq_mul]

/-- The projection `T_qQ → ξ_q` along `R`. -/
theorem sub_mem_xi (q : Q) (v : E) : v - H.lam q ![v] • H.reeb q ∈ H.xi q := by
  rw [mem_xi, sub_eq_add_neg, ← neg_smul, lam_add, lam_smul, lam_reeb]; ring

/-- **The splitting** `T_qQ = ℝ R(q) ⊕ ξ_q`. -/
theorem isCompl_reeb_xi (q : Q) : IsCompl (Submodule.span ℝ {H.reeb q}) (H.xi q) := by
  rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, Submodule.eq_top_iff']
  refine ⟨fun v hv hv' => ?_, fun v => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [mem_xi, lam_smul, lam_reeb, mul_one] at hv'
    rw [hv', zero_smul]
  · exact Submodule.mem_sup.2 ⟨H.lam q ![v] • H.reeb q,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), _, H.sub_mem_xi q v, by abel⟩

/-- **`ω` is a symplectic form on `ξ`**: it is non-degenerate there. -/
theorem om_nondeg_xi (q : Q) {v : E} (hv : v ∈ H.xi q) (h : ∀ u ∈ H.xi q, H.om q ![v, u] = 0) :
    v = 0 :=
  nondeg_of_isVolume H.dim' H.volume q (H.reeb_spec q) v (H.mem_xi.1 hv)
    fun u hu => h u (H.mem_xi.2 hu)

/-- **The kernel of `ω` is spanned by `R`.** -/
theorem mem_ker_om_iff (q : Q) (v : E) :
    (∀ u, H.om q ![v, u] = 0) ↔ v ∈ Submodule.span ℝ {H.reeb q} := by
  constructor
  · intro h
    have h1 : v - H.lam q ![v] • H.reeb q = 0 :=
      H.om_nondeg_xi q (H.sub_mem_xi q v) fun u _ => by
        rw [← twoL_apply, map_sub, map_smul]
        simp [twoL_apply, h u, H.om_reeb]
    exact Submodule.mem_span_singleton.2 ⟨_, (sub_eq_zero.1 h1).symm⟩
  · intro h u
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
    rw [← twoL_apply, map_smul]
    simp [twoL_apply, H.om_reeb]

/-- **(37)**: `ker ω ⊂ ker dλ`. -/
theorem ker_om_le (q : Q) {v : E} (h : ∀ u, H.om q ![v, u] = 0) (u : E) :
    dForm H.lam q ![v, u] = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ((H.mem_ker_om_iff q v).1 h)
  rw [← twoL_apply, map_smul]
  simp [twoL_apply, H.dlam_reeb]

end StableHamiltonian

end SFT
