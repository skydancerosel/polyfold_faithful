import GWMemoir.Comp51Bdd

/-!
# Theorem 5.1, part 4: the family `p ↦ b_p · (· ∘ ψ̄_p)` and its continuity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, Theorem 5.1
and Lemma 5.2 (the case `sc⁰`).

For jointly smooth `b : P × ℝ² → ℝ` and `Ψ : P × ℝ² → ℝ²` on a finite-dimensional parameter space
`P`, with the conditions of `c51_Hyp` on an open set `B ⊆ P` (`ψ_p = Ψ(p, ·)` a lift of a map of
the cylinder, injective modulo `ℤ (0, 1)`, with `|det Dψ_p|` bounded below, `|ψ_p¹(x) - x¹|` bounded,
and all derivatives of `b` and of `DΨ` bounded, locally uniformly in `p`), the family
`c51_core b Ψ p : u ↦ b_p · (u ∘ ψ̄_p)` of sc-operators of `E_m = H^{ℓ+m,δ_m}(ℝ × S¹)` satisfies:

* `c51_local_bound`: the operator norms on each level are bounded near every `p₀ ∈ B`;
* `c51_continuousAt_test`: on a test function `φ`, `p ↦ b_p · (φ ∘ ψ̄_p)` is continuous into every
  `H^{k,δ}`;
* **`c51_famC`**: on every level, `(p, u) ↦ b_p · (u ∘ ψ̄_p)` is continuous on `B × E_m`.

On a test function the derivatives of `b_p · (φ ∘ ψ_p)` vanish for `|s|` large, uniformly for `p`
near `p₀` (the displacement is bounded); after a cut-off in `p` and in `t` (`c51_cut`) the uniform
estimates of the compactly supported case apply.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg FamC Zs ae_snd_mem)
open GWMemoir.ChartChange (Term ev terms L0)
open GWMemoir.Reparam255 (PTerm rp255_spec rp255_pterms rp255_pL0 rp255_map_spec_pterms
  rp255_map_spec_pL0 rp255_pev rp255_ev_map_spec rp255_continuous_pev rp255_eventually_unif
  rp255_norm_le_of_small rp255_cK rp255_cK_nonneg rp255_contDiff_slice)

noncomputable section

namespace GWMemoir.Comp51

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ## 1. Cut-offs -/

/-- A smooth function of `t`, equal to `1` on `[0, 1]` and to `0` off `[-1, 2]`. -/
def c51_χ (t : ℝ) : ℝ := Real.smoothTransition (2 * t + 1) * Real.smoothTransition (3 - 2 * t)

lemma contDiff_c51_χ : ContDiff ℝ ∞ c51_χ :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
  ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

lemma c51_χ_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c51_χ t = 1 := by
  rw [c51_χ, Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), mul_one]

lemma c51_χ_zero {t : ℝ} (ht : t ∉ Icc (-1 : ℝ) 2) : c51_χ t = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h
  · rw [c51_χ, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [c51_χ, Real.smoothTransition.zero_of_nonpos (show 3 - 2 * t ≤ 0 by linarith), mul_zero]

/-- A smooth cut-off in the parameter, `1` near `p₀` and `0` off a given neighbourhood. -/
lemma c51_exists_cutP [FiniteDimensional ℝ P] {U : Set P} {p₀ : P} (hU : U ∈ 𝓝 p₀) :
    ∃ ρ : P → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ p, p ∉ U → ρ p = 0) ∧ ∀ᶠ p in 𝓝 p₀, ρ p = 1 := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  let f : ContDiffBump p₀ := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨f, f.contDiff, fun p hp => ?_, f.eventuallyEq_one.mono fun p hp => hp⟩
  have : p ∉ Function.support f := by rw [f.support_eq]; exact fun h => hp (hrU h)
  exact Function.notMem_support.1 this

/-- `ρ(p) χ(t) G(p, x)`. -/
def c51_cut (ρ : P → ℝ) (G : P × (ℝ × ℝ) → ℝ) (z : P × (ℝ × ℝ)) : ℝ :=
  ρ z.1 * c51_χ z.2.2 * G z

lemma c51_contDiff_cut {ρ : P → ℝ} (hρ : ContDiff ℝ ∞ ρ) {G : P × (ℝ × ℝ) → ℝ}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (c51_cut ρ G) :=
  ((hρ.comp contDiff_fst).mul (contDiff_c51_χ.comp (contDiff_snd.comp contDiff_snd))).mul hG

lemma c51_continuous_cut {ρ : P → ℝ} (hρ : ContDiff ℝ ∞ ρ) {G : P × (ℝ × ℝ) → ℝ}
    (hG : Continuous G) : Continuous (c51_cut ρ G) :=
  ((hρ.continuous.comp continuous_fst).mul
    (contDiff_c51_χ.continuous.comp (continuous_snd.comp continuous_snd))).mul hG

/-- The cut function vanishes off a compact set. -/
lemma c51_cut_vanish {ρ : P → ℝ} {G : P × (ℝ × ℝ) → ℝ} {U : Set P} {R : ℝ}
    (hρ : ∀ p, p ∉ U → ρ p = 0) (hG : ∀ p ∈ U, ∀ x : ℝ × ℝ, R < |x.1| → G (p, x) = 0) :
    ∀ z : P × (ℝ × ℝ), z.2 ∉ Icc (-R) R ×ˢ Icc (-1 : ℝ) 2 → c51_cut ρ G z = 0 := by
  intro z hz
  by_cases hp : z.1 ∈ U
  · rw [mem_prod, not_and_or] at hz
    rcases hz with h | h
    · rw [mem_Icc, ← abs_le, not_le] at h
      rw [c51_cut, hG z.1 hp z.2 h, mul_zero]
    · rw [c51_cut, c51_χ_zero h, mul_zero, zero_mul]
  · rw [c51_cut, hρ _ hp, zero_mul, zero_mul]

lemma c51_cut_eq {ρ : P → ℝ} (G : P × (ℝ × ℝ) → ℝ) {p : P} (hp : ρ p = 1) {x : ℝ × ℝ}
    (hx : x.2 ∈ Icc (0 : ℝ) 1) : c51_cut ρ G (p, x) = G (p, x) := by
  rw [c51_cut, hp, c51_χ_one hx, one_mul, one_mul]

lemma c51_compact_K (R : ℝ) : IsCompact (Icc (-R) R ×ˢ Icc (-1 : ℝ) 2) :=
  isCompact_Icc.prod isCompact_Icc

/-! ## 2. The hypotheses on a family -/

/-- **The hypotheses on a family** (Theorem 5.1 with (5.14) and (5.16)): `b, Ψ` jointly smooth,
`b` `1`-periodic in `t`, `Ψ(p, s, t + 1) = Ψ(p, s, t) + (0, 1)`, and for `p` in the open set `B`:
`ψ_p` injective modulo `ℤ (0, 1)`; all derivatives of `b` and of `DΨ` bounded, `|det Dψ_p|` bounded
below and `|ψ_p¹(x) - x¹|` bounded, locally uniformly in `p`. -/
structure c51_Hyp (B : Set P) (b : P × (ℝ × ℝ) → ℝ) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) : Prop where
  isOpen : IsOpen B
  smooth_b : ContDiff ℝ ∞ b
  smooth_Ψ : ContDiff ℝ ∞ Ψ
  per_b : ∀ p s t, b (p, (s, t + 1)) = b (p, (s, t))
  per_Ψ : ∀ p s t, Ψ (p, (s, t + 1)) = Ψ (p, (s, t)) + (0, 1)
  inj : ∀ p ∈ B, c51_InjMod fun x => Ψ (p, x)
  bdd_b : c51_Bdd B b
  bdd_Ψ : c51_Bdd B fun z => _root_.fderiv ℝ Ψ z
  det : ∀ p₀ ∈ B, ∃ c > 0, ∀ᶠ p in 𝓝 p₀, ∀ x, c ≤ |(_root_.fderiv ℝ (fun y => Ψ (p, y)) x).det|
  disp : ∀ p₀ ∈ B, ∃ M, ∀ᶠ p in 𝓝 p₀, ∀ x, |(Ψ (p, x)).1 - x.1| ≤ M

variable {B : Set P} {b : P × (ℝ × ℝ) → ℝ} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}

lemma c51_Hyp.pbdd (h : c51_Hyp B b Ψ) (i j : ℕ) :
    c51_PBdd B (rp255_pterms Ψ (rp255_pL0 b) i j) :=
  c51_PBdd.pterms h.smooth_Ψ h.bdd_Ψ (c51_PBdd.pL0 h.smooth_b h.bdd_b) i j

lemma c51_Hyp.cond (h : c51_Hyp B b Ψ) {p : P} (hp : p ∈ B) :
    ∃ c M, c51_Cond (fun x => Ψ (p, x)) c M := by
  obtain ⟨c, hc, hdet⟩ := h.det p hp
  obtain ⟨M, hM⟩ := h.disp p hp
  exact ⟨c, M, ⟨rp255_contDiff_slice h.smooth_Ψ p, fun s t => h.per_Ψ p s t, h.inj p hp, hc,
    hdet.self_of_nhds, hM.self_of_nhds⟩⟩

lemma c51_mem_terms {p : P} {i j : ℕ} {T : Term}
    (hT : T ∈ terms (fun x => Ψ (p, x)) (L0 fun x => b (p, x)) i j) :
    ∃ T₀ ∈ rp255_pterms Ψ (rp255_pL0 b) i j, T = rp255_spec p T₀ := by
  rw [← rp255_map_spec_pL0, ← rp255_map_spec_pterms] at hT
  obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.1 hT
  exact ⟨T₀, hT₀, rfl⟩

lemma c51_length_terms (p : P) (i j : ℕ) :
    (terms (fun x => Ψ (p, x)) (L0 fun x => b (p, x)) i j).length =
      (rp255_pterms Ψ (rp255_pL0 b) i j).length := by
  rw [← rp255_map_spec_pL0, ← rp255_map_spec_pterms, List.length_map]

lemma c51_Hyp.ok (h : c51_Hyp B b Ψ) {p : P} (hp : p ∈ B) :
    c51_Ok (fun x => b (p, x)) (fun x => Ψ (p, x)) := by
  refine ⟨h.cond hp, rp255_contDiff_slice h.smooth_b p, fun s t => h.per_b p s t,
    fun i j T hT => ?_⟩
  obtain ⟨C, -, hC⟩ := (h.pbdd i j).exists_bound hp
  obtain ⟨T₀, hT₀, rfl⟩ := c51_mem_terms hT
  exact ⟨C, fun x => hC.self_of_nhds T₀ hT₀ x⟩

/-! ## 3. The family -/

variable (ℓ : ℕ) (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs)

/-- **The family `p ↦ (u ↦ b_p · (u ∘ ψ̄_p))`** of sc-operators `E → E`. -/
def c51_core (b : P × (ℝ × ℝ) → ℝ) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (p : P) :
    ScOperator (Zs δs h0 hmono ℓ) (Zs δs h0 hmono ℓ) :=
  c51_opSc (fun x => Ψ (p, x)) ℓ δs h0 hmono (fun x => b (p, x))

/-- **Local bound of the operator norms** near every `p₀ ∈ B` ((5.20) with constants uniform near
`p₀`). -/
theorem c51_local_bound (h : c51_Hyp B b Ψ) {p₀ : P} (hp₀ : p₀ ∈ B) (k : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    ∃ C, ∀ᶠ p in 𝓝 p₀, ‖c51_opH (fun x => Ψ (p, x)) k hδ (fun x => b (p, x))‖ ≤ C := by
  obtain ⟨c, hc, hdet⟩ := h.det p₀ hp₀
  obtain ⟨M, hM⟩ := h.disp p₀ hp₀
  have hB : ∀ α : CylinderSobolev.idx k, ∃ B₀, 0 ≤ B₀ ∧ ∀ᶠ p in 𝓝 p₀,
      ∀ T ∈ rp255_pterms Ψ (rp255_pL0 b) α.1.1 α.1.2, ∀ x, |T.1 (p, x)| ≤ B₀ :=
    fun α => (h.pbdd α.1.1 α.1.2).exists_bound hp₀
  choose Bα hBα0 hBα using hB
  have hBt : 0 ≤ ∑ α, Bα α := Finset.sum_nonneg fun α _ => hBα0 α
  set N : ℕ := ∑ α : CylinderSobolev.idx k, (rp255_pterms Ψ (rp255_pL0 b) α.1.1 α.1.2).length
  refine ⟨Fintype.card (CylinderSobolev.idx k) * N * ((∑ α, Bα α) * Real.exp (δ * M)) * κ c, ?_⟩
  filter_upwards [hdet, hM, h.isOpen.mem_nhds hp₀, Filter.eventually_all.2 hBα] with
    p hpd hpM hpB hpb
  have hψ : c51_Cond (fun x => Ψ (p, x)) c M :=
    ⟨rp255_contDiff_slice h.smooth_Ψ p, fun s t => h.per_Ψ p s t, h.inj p hpB, hc, hpd, hpM⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (by positivity)
    (by positivity)) (κ_nonneg c)) fun u => ?_
  refine c51_norm_opH_le (h.ok hpB) hψ hBt ?_ ?_ u
  · intro α T hT x
    obtain ⟨T₀, hT₀, rfl⟩ := c51_mem_terms hT
    exact (hpb α T₀ hT₀ x).trans
      (Finset.single_le_sum (f := Bα) (fun α _ => hBα0 α) (Finset.mem_univ α))
  · intro α
    rw [c51_length_terms]
    exact Finset.single_le_sum
      (f := fun α : CylinderSobolev.idx k => (rp255_pterms Ψ (rp255_pL0 b) α.1.1 α.1.2).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)

/-! ## 4. Continuity on test functions -/

/-- The weak derivative `(i, j)` of `b_p · (φ ∘ ψ_p)`, weighted, as a function of `(p, x)`. -/
def c51_G (b : P × (ℝ × ℝ) → ℝ) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (δ : ℝ) (i j : ℕ)
    (φ : ℝ × ℝ → ℝ) (z : P × (ℝ × ℝ)) : ℝ :=
  wt δ z.2 * rp255_pev Ψ (rp255_pterms Ψ (rp255_pL0 b) i j) φ z

lemma c51_wdv_core_toH (h : c51_Hyp B b Ψ) {p : P} (hp : p ∈ B) {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (α : CylinderSobolev.idx k) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    (wdvCLM k hδ α (c51_opH (fun x => Ψ (p, x)) k hδ (fun x => b (p, x)) (toH k hδ hφ)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => c51_G b Ψ δ α.1.1 α.1.2 φ (p, x) := by
  refine (c51_wdv_opH_toH (h.ok hp) α hφ).trans (ae_of_all _ fun x => ?_)
  simp only [c51_G]
  rw [← rp255_map_spec_pL0, ← rp255_map_spec_pterms, rp255_ev_map_spec]

lemma c51_continuous_G (h : c51_Hyp B b Ψ) (δ : ℝ) (i j : ℕ) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : Continuous (c51_G b Ψ δ i j φ) :=
  ((continuous_wt δ).comp continuous_snd).mul (rp255_continuous_pev h.smooth_Ψ.continuous hφ
    fun T hT => ((h.pbdd i j) T hT).1.continuous)

/-- A sum of terms applied to a test function vanishes where `|Ψ¹|` is large. -/
lemma c51_pev_eq_zero {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    ∀ L : List (PTerm P), ∃ R, ∀ z, R < |(Ψ z).1| → rp255_pev Ψ L φ z = 0
  | [] => ⟨0, fun _ _ => rfl⟩
  | T :: L => by
    obtain ⟨R₁, h₁⟩ := c51_pev_eq_zero hφ L
    obtain ⟨R₂, h₂⟩ := (hφ.pD T.2.1 T.2.2).bddSupp
    refine ⟨max R₁ R₂, fun z hz => ?_⟩
    simp only [rp255_pev]
    have e := h₂ (Ψ z).1 (Ψ z).2 (lt_of_le_of_lt (le_max_right _ _) hz)
    rw [Prod.mk.eta] at e
    rw [e, mul_zero, zero_add, h₁ z (lt_of_le_of_lt (le_max_left _ _) hz)]

/-- With the displacement bounded by `M`: vanishing for `R + M < |x¹|`. -/
lemma c51_vanish_of_disp {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} {G : P × (ℝ × ℝ) → ℝ} {R M : ℝ}
    (hG : ∀ z, R < |(Ψ z).1| → G z = 0) {p : P} (hp : ∀ x, |(Ψ (p, x)).1 - x.1| ≤ M)
    (x : ℝ × ℝ) (hx : R + M < |x.1|) : G (p, x) = 0 := by
  refine hG (p, x) ?_
  have h1 := hp x
  have h2 : |x.1| ≤ |(Ψ (p, x)).1| + |(Ψ (p, x)).1 - x.1| := by
    have := abs_sub_abs_le_abs_sub x.1 (Ψ (p, x)).1
    rw [abs_sub_comm] at this
    linarith
  linarith

lemma c51_ae_strip : ∀ᵐ x ∂cyl, x.2 ∈ Icc (0 : ℝ) 1 :=
  ae_snd_mem.mono fun _ hx => Ioc_subset_Icc_self hx

/-- **On a test function, `p ↦ b_p · (φ ∘ ψ̄_p)` is continuous** into `H^{k,δ}`. -/
theorem c51_continuousAt_test [FiniteDimensional ℝ P] (h : c51_Hyp B b Ψ) {p₀ : P}
    (hp₀ : p₀ ∈ B) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    ContinuousAt (fun p => c51_opH (fun x => Ψ (p, x)) k hδ (fun x => b (p, x))
      (toH k hδ hφ)) p₀ := by
  obtain ⟨M, hM⟩ := h.disp p₀ hp₀
  have hU : {p | ∀ x, |(Ψ (p, x)).1 - x.1| ≤ M} ∩ B ∈ 𝓝 p₀ :=
    Filter.inter_mem hM (h.isOpen.mem_nhds hp₀)
  obtain ⟨ρ, hρs, hρ0, hρ1⟩ := c51_exists_cutP hU
  have hR : ∀ α : CylinderSobolev.idx k, ∃ R, ∀ z, R < |(Ψ z).1| →
      rp255_pev Ψ (rp255_pterms Ψ (rp255_pL0 b) α.1.1 α.1.2) φ z = 0 :=
    fun α => c51_pev_eq_zero hφ _
  choose Rα hRα using hR
  set R : ℝ := (∑ α, |Rα α|) + M
  have hRle : ∀ α, Rα α + M ≤ R := fun α => by
    have := Finset.single_le_sum (f := fun α => |Rα α|) (fun α _ => abs_nonneg _)
      (Finset.mem_univ α)
    have := le_abs_self (Rα α)
    simp only [R]; linarith
  set K := Icc (-R) R ×ˢ Icc (-1 : ℝ) 2
  have hK : IsCompact K := c51_compact_K R
  have hGv : ∀ α : CylinderSobolev.idx k, ∀ p ∈ {p | ∀ x, |(Ψ (p, x)).1 - x.1| ≤ M} ∩ B,
      ∀ x : ℝ × ℝ, R < |x.1| → c51_G b Ψ δ α.1.1 α.1.2 φ (p, x) = 0 := by
    intro α p hp x hx
    simp only [c51_G]
    rw [c51_vanish_of_disp (hRα α) hp.1 x (lt_of_le_of_lt (hRle α) hx), mul_zero]
  have hcv : ∀ α : CylinderSobolev.idx k, ∀ z : P × (ℝ × ℝ), z.2 ∉ K →
      c51_cut ρ (c51_G b Ψ δ α.1.1 α.1.2 φ) z = 0 := fun α => c51_cut_vanish hρ0 (hGv α)
  rw [Metric.continuousAt_iff']
  intro ε hε
  set n : ℝ := (Fintype.card (CylinderSobolev.idx k) : ℝ)
  set η := ε / ((n + 1) * (rp255_cK K + 1)) with hη_def
  have hcK := rp255_cK_nonneg K
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hη : 0 < η := by positivity
  have hev : ∀ α : CylinderSobolev.idx k, ∀ᶠ p in 𝓝 p₀, ∀ x,
      |c51_cut ρ (c51_G b Ψ δ α.1.1 α.1.2 φ) (p, x) -
        c51_cut ρ (c51_G b Ψ δ α.1.1 α.1.2 φ) (p₀, x)| ≤ η :=
    fun α => rp255_eventually_unif hK (c51_continuous_cut hρs (c51_continuous_G h δ _ _ hφ.smooth))
      (hcv α) p₀ hη
  have hρp₀ : ρ p₀ = 1 := hρ1.self_of_nhds
  filter_upwards [Filter.eventually_all.2 hev, h.isOpen.mem_nhds hp₀, hρ1] with p hp hpB hρp
  rw [dist_eq_norm]
  refine (norm_H_le_sum _).trans_lt ?_
  have hα : ∀ α : CylinderSobolev.idx k, ‖wdv (H.toSub
      (c51_opH (fun x => Ψ (p, x)) k hδ (fun x => b (p, x)) (toH k hδ hφ) -
        c51_opH (fun x => Ψ (p₀, x)) k hδ (fun x => b (p₀, x)) (toH k hδ hφ))) α‖ ≤
        η * rp255_cK K := by
    intro α
    change ‖wdvCLM k hδ α (_ - _)‖ ≤ _
    rw [map_sub]
    refine rp255_norm_le_of_small hK hη.le ?_ (hp α) (fun x hx => by
      rw [hcv α (p, x) hx, hcv α (p₀, x) hx, sub_zero])
    filter_upwards [Lp.coeFn_sub (wdvCLM k hδ α
        (c51_opH (fun x => Ψ (p, x)) k hδ (fun x => b (p, x)) (toH k hδ hφ)))
        (wdvCLM k hδ α
        (c51_opH (fun x => Ψ (p₀, x)) k hδ (fun x => b (p₀, x)) (toH k hδ hφ))),
      c51_wdv_core_toH h hpB hδ α hφ, c51_wdv_core_toH h hp₀ hδ α hφ, c51_ae_strip] with
      x e1 e2 e3 hx
    rw [e1, Pi.sub_apply, e2, e3, c51_cut_eq _ hρp hx, c51_cut_eq _ hρp₀ hx]
  calc _ ≤ ∑ _α : CylinderSobolev.idx k, η * rp255_cK K := Finset.sum_le_sum fun α _ => hα α
    _ = n * (η * rp255_cK K) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ < ε := by
      have e : η * ((n + 1) * (rp255_cK K + 1)) = ε := by
        rw [hη_def]; field_simp
      have : n * rp255_cK K < (n + 1) * (rp255_cK K + 1) := by nlinarith
      nlinarith

/-- **Joint continuity on every level** (`FamC`, Lemma 5.2 with parameters): `(p, u) ↦
b_p · (u ∘ ψ̄_p)` is continuous on `B × E_m`. -/
theorem c51_famC [FiniteDimensional ℝ P] (h : c51_Hyp B b Ψ) :
    FamC B (c51_core ℓ δs h0 hmono b Ψ) := by
  intro m
  rintro ⟨p₀, u₀⟩ ⟨hp₀, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, hC⟩ := c51_local_bound h hp₀ (ℓ + m) (δ_nonneg δs h0 hmono m)
  refine GWMemoir.Neck.continuousAt_apply_of_dense
    (fun p => c51_opH (fun x => Ψ (p, x)) (ℓ + m) (δ_nonneg δs h0 hmono m) (fun x => b (p, x)))
    hC (dense_test (ℓ + m) _) ?_ u₀
  rintro _ ⟨φ, hφ, rfl⟩
  exact c51_continuousAt_test h hp₀ _ _ hφ

end GWMemoir.Comp51
