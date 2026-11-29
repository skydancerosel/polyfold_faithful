import GWMemoir.Reparam255Param
import GWMemoir.ScSmoothHatAllTerm
import GWMemoir.ScSmoothHatShift

/-!
# Theorem 2.55, part 3: the family `p ↦ b_p · (· ∘ ψ_p)` of sc-operators, and its continuity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.55, p. 56.

Let `K` be a compact set in the open strip `ℝ × (0,1)` of the cylinder `ℝ × S¹`.  For `ψ` smooth,
injective on `K` with invertible derivative there and `ψ(K) ⊆ ℝ × (0,1)` (`rp255_Cond`), and `b`
smooth with `tsupport b ⊆ K`, `u ↦ b · (u ∘ ψ)` is a bounded operator on every level of the scale
`E_m = H^{ℓ+m,δ_m}(ℝ × S¹)` (`rp255_opH`, `rp255_opSc`; it is `0` when the conditions do not
hold).

For jointly smooth `b, Ψ : P × ℝ² → ·` on a finite-dimensional parameter space `P`, with the
conditions on an open set `B ⊆ P` (`rp255_Hyp`), the family `rp255_core b Ψ p` of sc-operators
`E → E` satisfies:

* `rp255_local_bound`: the operator norms on each level are bounded near every `p₀ ∈ B` (the
  determinant of `Dψ_p` stays away from `0` on `K` and the coefficients of the chain rule are
  bounded uniformly);
* `rp255_continuousAt_test`: on a test function `φ`, `p ↦ b_p · (φ ∘ ψ_p)` is continuous into
  every `H^{k,δ}` (uniform convergence of the derivatives on `K`);
* **`rp255_famC`**: on every level, `(p, u) ↦ b_p · (u ∘ ψ_p)` is continuous on `B × E_m`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg FamC Zs)

noncomputable section

namespace GWMemoir.Reparam255

open GWMemoir.ChartChange

section Ops

variable (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKs : K ⊆ openStrip)

/-- The conditions on `ψ` of a change of disc charts on `K`. -/
def rp255_Cond (ψ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ InjOn ψ K ∧ (∀ x ∈ K, (fderiv ℝ ψ x).det ≠ 0) ∧ MapsTo ψ K openStrip

variable {K}

/-- The change of disc charts `(K, ψ)`. -/
def rp255_cc {ψ : ℝ × ℝ → ℝ × ℝ} (h : rp255_Cond K ψ) : ChartChange :=
  ⟨K, ψ, hK, hKs, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

@[simp] lemma rp255_cc_K {ψ : ℝ × ℝ → ℝ × ℝ} (h : rp255_Cond K ψ) : (rp255_cc hK hKs h).K = K :=
  rfl

@[simp] lemma rp255_cc_ψ {ψ : ℝ × ℝ → ℝ × ℝ} (h : rp255_Cond K ψ) :
    (rp255_cc hK hKs h).ψ = ψ := rfl

/-- The conditions on `(b, ψ)`. -/
def rp255_Ok (b : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  (ContDiff ℝ ∞ b ∧ tsupport b ⊆ K) ∧ rp255_Cond K ψ

open Classical in
/-- **`u ↦ b · (u ∘ ψ)` on `H^{k,d} → H^{k,d'}`**, and `0` if the conditions do not hold. -/
def rp255_opH (b : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) (k : ℕ) {d d' : ℝ} (hd : 0 ≤ d)
    (hd' : 0 ≤ d') : H k hd →L[ℝ] H k hd' :=
  if h : rp255_Ok (K := K) b ψ then ChartChange.op (rp255_cc hK hKs h.2) k hd h.1.1 h.1.2 hd'
  else 0

lemma rp255_opH_of {b : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} (h : rp255_Ok (K := K) b ψ) (k : ℕ)
    {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    rp255_opH hK hKs b ψ k hd hd' = ChartChange.op (rp255_cc hK hKs h.2) k hd h.1.1 h.1.2 hd' :=
  dif_pos h

lemma rp255_opH_not {b : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} (h : ¬ rp255_Ok (K := K) b ψ) (k : ℕ)
    {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') : rp255_opH hK hKs b ψ k hd hd' = 0 :=
  dif_neg h

/-- The operators commute with the inclusions of the levels. -/
lemma rp255_inclH_opH (b : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) {k k' : ℕ} {d d₁ : ℝ}
    {hd : 0 ≤ d} {hd₁ : 0 ≤ d₁} (hk : k ≤ k') (hdd : d ≤ d₁) (u : H k' hd₁) :
    inclH hd hd₁ hk hdd (rp255_opH hK hKs b ψ k' hd₁ hd₁ u) =
      rp255_opH hK hKs b ψ k hd hd (inclH hd hd₁ hk hdd u) := by
  by_cases h : rp255_Ok (K := K) b ψ
  · rw [rp255_opH_of hK hKs h, rp255_opH_of hK hKs h]
    exact inclH_op _ _ _ _ hk hdd hdd u
  · rw [rp255_opH_not hK hKs h, rp255_opH_not hK hKs h]; simp

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The sc-operator `u ↦ b · (u ∘ ψ)`** on `E_m = H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
def rp255_opSc (b : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) : ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) where
  lvl m := rp255_opH hK hKs b ψ (ℓ + m) (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m)
  incl_comm m x := rp255_inclH_opH hK hKs b ψ (Nat.le_succ (ℓ + m)) (hmono (Nat.lt_succ_self m)).le x

lemma rp255_opSc_apply (b : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) (m : ℕ) (x : (Zs δ h0 hmono ℓ) m) :
    rp255_opSc hK hKs ℓ δ h0 hmono b ψ m x =
      rp255_opH hK hKs b ψ (ℓ + m) (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m) x := rfl

end Ops

/-! ## The parametrized family -/

section Family

variable {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openStrip)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The hypotheses on a family**: `b, Ψ` jointly smooth, `b(p, x) = 0` for `x ∉ K`, and
`ψ_p = Ψ(p, ·)` a change of disc charts on `K` for every `p` in the open set `B`. -/
structure rp255_Hyp (K : Set (ℝ × ℝ)) (B : Set P) (b : P × (ℝ × ℝ) → ℝ)
    (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) : Prop where
  isOpen : IsOpen B
  smooth_b : ContDiff ℝ ∞ b
  supp_b : ∀ z : P × (ℝ × ℝ), z.2 ∉ K → b z = 0
  smooth_Ψ : ContDiff ℝ ∞ Ψ
  cond : ∀ p ∈ B, rp255_Cond K fun x => Ψ (p, x)

variable {B : Set P} {b : P × (ℝ × ℝ) → ℝ} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}

lemma rp255_contDiff_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : P × (ℝ × ℝ) → F} (hG : ContDiff ℝ ∞ G) (p : P) : ContDiff ℝ ∞ fun x => G (p, x) :=
  hG.comp (contDiff_const.prodMk contDiff_id)

lemma rp255_tsupport_slice (hKc : IsClosed K) {G : P × (ℝ × ℝ) → ℝ}
    (hG : ∀ z : P × (ℝ × ℝ), z.2 ∉ K → G z = 0) (p : P) : tsupport (fun x => G (p, x)) ⊆ K :=
  closure_minimal (fun x hx => by_contra fun h => hx (hG (p, x) h)) hKc

lemma rp255_Hyp.ok (h : rp255_Hyp K B b Ψ) (hK : IsCompact K) {p : P} (hp : p ∈ B) :
    rp255_Ok (K := K) (fun x => b (p, x)) (fun x => Ψ (p, x)) :=
  ⟨⟨rp255_contDiff_slice h.smooth_b p, rp255_tsupport_slice hK.isClosed h.supp_b p⟩, h.cond p hp⟩

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The family `p ↦ (u ↦ b_p · (u ∘ ψ_p))`** of sc-operators `E → E`. -/
def rp255_core (b : P × (ℝ × ℝ) → ℝ) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (p : P) :
    ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  rp255_opSc hK hKs ℓ δ h0 hmono (fun x => b (p, x)) (fun x => Ψ (p, x))

/-! ### The weak derivatives on test functions -/

/-- The weak derivatives of `a · (φ ∘ ψ)` for a test function `φ`. -/
lemma rp255_wdv_op_toH (D : ChartChange) {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (haK : tsupport a ⊆ D.K) {k : ℕ} {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (α : CylinderSobolev.idx k)
    {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    (wdv (H.toSub (ChartChange.op D k hd ha haK hd' (toH k hd hφ))) α : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => wt d' x * ev D.ψ (terms D.ψ (L0 a) α.1.1 α.1.2) φ x := by
  change (wdv (⟨evL D k hd (L0 a) (toH k hd hφ), memH_evL ha haK hd' _⟩ : Hsub k hd') α :
    ℝ × ℝ → ℝ) =ᵐ[cyl] _
  rw [wdv_evL ha haK hd' _ α]
  have hG := good_terms D.smooth (good_L0 (D := D) ha haK) α.1.1 α.1.2
  rw [zero_add] at hG
  filter_upwards [evL_wtL (δ' := d') hG.cgood (toH k hd hφ),
    evL_toH (mem_idx.1 α.2) hφ hG] with x e1 e2
  rw [e1, e2]

/-- The weak derivative `α` of `b_p · (φ ∘ ψ_p)`, as a function of `(p, x)`. -/
def rp255_G (b : P × (ℝ × ℝ) → ℝ) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (d' : ℝ) (i j : ℕ)
    (φ : ℝ × ℝ → ℝ) (z : P × (ℝ × ℝ)) : ℝ :=
  wt d' z.2 * rp255_pev Ψ (rp255_pterms Ψ (rp255_pL0 b) i j) φ z

lemma rp255_wdv_core_toH (h : rp255_Hyp K B b Ψ) {p : P} (hp : p ∈ B) {k : ℕ} {d d' : ℝ}
    (hd : 0 ≤ d) (hd' : 0 ≤ d') (α : CylinderSobolev.idx k) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    (wdvCLM k hd' α (rp255_opH hK hKs (fun x => b (p, x)) (fun x => Ψ (p, x)) k hd hd'
      (toH k hd hφ)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => rp255_G b Ψ d' α.1.1 α.1.2 φ (p, x) := by
  rw [rp255_opH_of hK hKs (h.ok hK hp)]
  refine (rp255_wdv_op_toH _ _ _ hd hd' α hφ).trans (ae_of_all _ fun x => ?_)
  simp only [rp255_G, rp255_cc_ψ]
  rw [← rp255_map_spec_pL0, ← rp255_map_spec_pterms, rp255_ev_map_spec]

lemma rp255_Hyp.pgood (h : rp255_Hyp K B b Ψ) (hK : IsCompact K) (i j : ℕ) :
    rp255_PGood K (rp255_pterms Ψ (rp255_pL0 b) i j) :=
  rp255_PGood.pterms hK.isClosed h.smooth_Ψ (rp255_PGood.pL0 h.smooth_b h.supp_b) i j

include hK in
lemma rp255_continuous_G (h : rp255_Hyp K B b Ψ) (d' : ℝ) (i j : ℕ) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : Continuous (rp255_G b Ψ d' i j φ) :=
  ((continuous_wt d').comp continuous_snd).mul (rp255_continuous_pev h.smooth_Ψ.continuous hφ
    fun T hT => ((h.pgood hK i j) T hT).1.continuous)

include hK in
lemma rp255_G_eq_zero (h : rp255_Hyp K B b Ψ) (d' : ℝ) (i j : ℕ) (φ : ℝ × ℝ → ℝ)
    {z : P × (ℝ × ℝ)} (hz : z.2 ∉ K) : rp255_G b Ψ d' i j φ z = 0 := by
  simp only [rp255_G]
  rw [rp255_pev_eq_zero hz fun T hT => ((h.pgood hK i j) T hT).2, mul_zero]

/-! ### Local bounds -/

lemma rp255_continuous_fderiv_slice (h : rp255_Hyp K B b Ψ) :
    Continuous fun z : P × (ℝ × ℝ) => fderiv ℝ (fun y => Ψ (z.1, y)) z.2 := by
  have h1 : ContDiff ℝ ∞ (Function.uncurry fun (z : P × (ℝ × ℝ)) (y : ℝ × ℝ) => Ψ (z.1, y)) :=
    h.smooth_Ψ.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact (h1.fderiv (n := 0) contDiff_snd (by exact_mod_cast le_top)).continuous

lemma rp255_continuous_det (h : rp255_Hyp K B b Ψ) :
    Continuous fun z : P × (ℝ × ℝ) => |(fderiv ℝ (fun y => Ψ (z.1, y)) z.2).det| :=
  (ContinuousLinearMap.continuous_det.comp (rp255_continuous_fderiv_slice h)).abs

include hK hKs in
/-- The determinant of `Dψ_p` stays away from `0` on `K` near `p₀ ∈ B`. -/
lemma rp255_eventually_det (h : rp255_Hyp K B b Ψ) {p₀ : P} (hp₀ : p₀ ∈ B) :
    ∃ c > 0, ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, c ≤ |(fderiv ℝ (fun y => Ψ (p, y)) x).det| := by
  obtain ⟨c, hc, hcK⟩ := (rp255_cc hK hKs (h.cond p₀ hp₀)).exists_det_lower
  refine ⟨c / 2, by positivity, ?_⟩
  have hP : ∀ x ∈ K, ∀ᶠ z : P × (ℝ × ℝ) in 𝓝 (p₀, x),
      c / 2 < |(fderiv ℝ (fun y => Ψ (z.1, y)) z.2).det| := by
    intro x hx
    have hcx : c / 2 < |(fderiv ℝ (fun y => Ψ ((p₀, x).1, y)) (p₀, x).2).det| := by
      have := hcK x hx
      simp only [rp255_cc_ψ] at this
      simp only
      linarith
    exact ((rp255_continuous_det h).continuousAt (x := (p₀, x))).eventually (lt_mem_nhds hcx)
  filter_upwards [hK.eventually_forall_of_forall_eventually
    (P := fun p y => c / 2 < |(fderiv ℝ (fun y' => Ψ (p, y')) y).det|) hP] with p hp x hx
  exact (hp x hx).le

/-- **Local bound of the operator norms** near every `p₀ ∈ B`. -/
theorem rp255_local_bound [FiniteDimensional ℝ P] (h : rp255_Hyp K B b Ψ) {p₀ : P}
    (hp₀ : p₀ ∈ B) (k : ℕ) {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    ∃ C, ∀ᶠ p in 𝓝 p₀,
      ‖rp255_opH hK hKs (fun x => b (p, x)) (fun x => Ψ (p, x)) k hd hd'‖ ≤ C := by
  obtain ⟨c, hc, hdet⟩ := rp255_eventually_det hK hKs h hp₀
  have hS : IsCompact (Metric.closedBall p₀ 1) := isCompact_closedBall p₀ 1
  have hB : ∀ α : CylinderSobolev.idx k, ∃ B₀, 0 ≤ B₀ ∧
      ∀ T ∈ rp255_pwtL d' (rp255_pterms Ψ (rp255_pL0 b) α.1.1 α.1.2),
        ∀ p ∈ Metric.closedBall p₀ 1, ∀ x, |T.1 (p, x)| ≤ B₀ :=
    fun α => ((h.pgood hK α.1.1 α.1.2).pcont.pwtL d').exists_bound hK hS
  choose Bα hBα0 hBα using hB
  have hBt : 0 ≤ ∑ α, Bα α := Finset.sum_nonneg fun α _ => hBα0 α
  refine ⟨Fintype.card (CylinderSobolev.idx k) *
    ((∑ α : CylinderSobolev.idx k, (rp255_pterms Ψ (rp255_pL0 b) α.1.1 α.1.2).length : ℕ) : ℝ) *
      (∑ α, Bα α) * rp255_κ c, ?_⟩
  filter_upwards [hdet, h.isOpen.mem_nhds hp₀, Metric.closedBall_mem_nhds p₀ one_pos] with
    p hp hpB hpS
  rw [rp255_opH_of hK hKs (h.ok hK hpB)]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (by positivity) hBt)
    (rp255_κ_nonneg c)) fun u => ?_
  refine rp255_norm_op_le _ hc (fun x hx => hp x hx) _ _ hd' hBt ?_ ?_ u
  · intro α T hT x
    rw [rp255_cc_ψ, ← rp255_map_spec_pL0, ← rp255_map_spec_pterms, ← rp255_map_spec_pwtL] at hT
    obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.1 hT
    exact (hBα α T₀ hT₀ p hpS x).trans
      (Finset.single_le_sum (f := Bα) (fun α _ => hBα0 α) (Finset.mem_univ α))
  · intro α
    rw [rp255_cc_ψ, ← rp255_map_spec_pL0, ← rp255_map_spec_pterms, List.length_map]
    exact Finset.single_le_sum (f := fun α : CylinderSobolev.idx k => (rp255_pterms Ψ (rp255_pL0 b) α.1.1 α.1.2).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)

/-! ### Continuity in the parameter -/

/-- **On a test function, `p ↦ b_p · (φ ∘ ψ_p)` is continuous** into `H^{k,d'}`. -/
theorem rp255_continuousAt_test (h : rp255_Hyp K B b Ψ) {p₀ : P} (hp₀ : p₀ ∈ B) (k : ℕ)
    {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    ContinuousAt (fun p => rp255_opH hK hKs (fun x => b (p, x)) (fun x => Ψ (p, x)) k hd hd'
      (toH k hd hφ)) p₀ := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  set n : ℝ := (Fintype.card (CylinderSobolev.idx k) : ℝ)
  set η := ε / ((n + 1) * (rp255_cK K + 1)) with hη_def
  have hcK := rp255_cK_nonneg K
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hη : 0 < η := by positivity
  have hev : ∀ α : CylinderSobolev.idx k, ∀ᶠ p in 𝓝 p₀, ∀ x, |rp255_G b Ψ d' α.1.1 α.1.2 φ (p, x) -
      rp255_G b Ψ d' α.1.1 α.1.2 φ (p₀, x)| ≤ η :=
    fun α => rp255_eventually_unif hK (rp255_continuous_G hK h d' _ _ hφ.smooth)
      (fun z hz => rp255_G_eq_zero hK h d' _ _ φ hz) p₀ hη
  filter_upwards [Filter.eventually_all.2 hev, h.isOpen.mem_nhds hp₀] with p hp hpB
  rw [dist_eq_norm]
  refine (norm_H_le_sum _).trans_lt ?_
  have hα : ∀ α : CylinderSobolev.idx k, ‖wdv (H.toSub
      (rp255_opH hK hKs (fun x => b (p, x)) (fun x => Ψ (p, x)) k hd hd' (toH k hd hφ) -
        rp255_opH hK hKs (fun x => b (p₀, x)) (fun x => Ψ (p₀, x)) k hd hd' (toH k hd hφ))) α‖ ≤
        η * rp255_cK K := by
    intro α
    change ‖wdvCLM k hd' α (_ - _)‖ ≤ _
    rw [map_sub]
    refine rp255_norm_le_of_small hK hη.le ?_ (hp α) (fun x hx => by
      rw [rp255_G_eq_zero hK h d' _ _ φ (z := (p, x)) hx,
        rp255_G_eq_zero hK h d' _ _ φ (z := (p₀, x)) hx, sub_zero])
    filter_upwards [Lp.coeFn_sub (wdvCLM k hd' α
        (rp255_opH hK hKs (fun x => b (p, x)) (fun x => Ψ (p, x)) k hd hd' (toH k hd hφ)))
        (wdvCLM k hd' α
        (rp255_opH hK hKs (fun x => b (p₀, x)) (fun x => Ψ (p₀, x)) k hd hd' (toH k hd hφ))),
      rp255_wdv_core_toH hK hKs h hpB hd hd' α hφ,
      rp255_wdv_core_toH hK hKs h hp₀ hd hd' α hφ] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
  calc _ ≤ ∑ _α : CylinderSobolev.idx k, η * rp255_cK K := Finset.sum_le_sum fun α _ => hα α
    _ = n * (η * rp255_cK K) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ < ε := by
      have e : η * ((n + 1) * (rp255_cK K + 1)) = ε := by
        rw [hη_def]; field_simp
      have : n * rp255_cK K < (n + 1) * (rp255_cK K + 1) := by nlinarith
      nlinarith

/-- **Joint continuity on every level** (`FamC`): `(p, u) ↦ b_p · (u ∘ ψ_p)` is continuous on
`B × E_m`. -/
theorem rp255_famC [FiniteDimensional ℝ P] (h : rp255_Hyp K B b Ψ) :
    FamC B (rp255_core hK hKs ℓ δ h0 hmono b Ψ) := by
  intro m
  rintro ⟨p₀, u₀⟩ ⟨hp₀, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, hC⟩ := rp255_local_bound hK hKs h hp₀ (ℓ + m) (δ_nonneg δ h0 hmono m)
    (δ_nonneg δ h0 hmono m)
  refine GWMemoir.Neck.continuousAt_apply_of_dense
    (fun p => rp255_opH hK hKs (fun x => b (p, x)) (fun x => Ψ (p, x)) (ℓ + m)
      (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m)) hC (dense_test (ℓ + m) _) ?_ u₀
  rintro _ ⟨φ, hφ, rfl⟩
  exact rp255_continuousAt_test hK hKs h hp₀ _ _ _ hφ

end Family

end GWMemoir.Reparam255
