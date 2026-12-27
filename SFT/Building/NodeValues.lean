import SFT.Building.PiecesNearHol
import SFT.Building.NodeTransition

/-!
# Convergence of the values and the remainders at a nodal pair in the weighted spaces

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, (2.4), (2.5) (gluing with `β`); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*,
arXiv 1808.07147, Lectures 7, 8. The argument is ours; at the interface pairs it is `exists_ifaceVal_tendsto`.

* **`exists_nodeVal_tendsto`**: two maps on half-cylinders, which are one map on a neck of length `R_i → ∞` or are defined on the whole half-cylinders, with values `b_i → b₀` and remainders
  which converge in `H³` on bounded parts and decay with a rate `μ > δ₀` up to beyond the middle of the neck, have the coordinates `(b_i, h_i)` of our charts, and `h_i → h₀` in `H^{3,δ₀}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

variable {N : ℕ} {β : ℝ → ℝ}

/-- The two halves of a remainder, glued with `β`, are the remainder. -/
theorem halfCut_glue (hβ : IsCutoff β) {f f' : ℝ × ℝ → Tgt N} {R : ℝ} {p q : ℝ × ℝ} (hR : 4 < R) (hpq : p.1 + q.1 = R) (hp : 0 ≤ p.1) (h : 0 < p.1 → p.1 < R → f p = f' q) (b : Tgt N) (hb : p.1 < R) :
    β (p.1 - R / 2) • (b + halfCut β True R f p) + β (-(p.1 - R / 2)) • (b + halfCut β True R f' q) = b + f p := by
  set x := p.1 - R / 2 with hx
  have hqx : q.1 - R / 2 = -x := by linarith
  have a1 : β x • halfCut β True R f p = (β x * splitCut β x) • f p := by
    rw [halfCut, if_pos trivial]
    split_ifs with h6
    · rw [smul_smul]
    · rw [hβ.zero_of_ge (by linarith), zero_smul, zero_mul, zero_smul]
  have a2 : β (-x) • halfCut β True R f' q = (β (-x) * splitCut β (-x)) • f p := by
    rcases hp.eq_or_lt with h7 | h7
    · rw [hβ.zero_of_ge (s := -x) (by linarith), zero_mul, zero_smul, zero_smul]
    · rw [halfCut, if_pos trivial, h h7 hb]
      split_ifs with h6
      · rw [hqx, smul_smul]
      · rw [hβ.zero_of_ge (s := -x) (by linarith), zero_smul, zero_mul, zero_smul]
  have s1 := hβ.symm x
  have s2 := splitCut_sum hβ x
  rw [smul_add, smul_add, a1, a2]
  calc _ = (β (-x) + β x) • b + (β x * splitCut β x + β (-x) * splitCut β (-x)) • f p := by module
    _ = _ := by rw [s1, s2, one_smul, one_smul]

variable {ι : Type*} {l : Filter ι} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **Convergence of the values and the remainders at a nodal pair in the weighted norm.** -/
theorem exists_nodeVal_tendsto (hβ : IsCutoff β) {μ : ℝ} (hμ : δ 0 < μ) {a : ι → ℂ} (ha : Tendsto a l (𝓝 0)) {b : ι → Tgt N} {vx vy : ι → ℝ × ℝ → Tgt N} {h₀ : (orbitSc N δ h0 hmono) 0} {S M : ℝ}
    (rev : ∀ᶠ i in l, a i ≠ 0 → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < glLength (a i) → vx i p = vy i (glLength (a i) - p.1, glTwist (a i) - p.2))
    (tx : ∀ᶠ i in l, DecaysOn S M μ (a i ≠ 0) (glLength (a i)) fun p => vx i p - b i) (ty : ∀ᶠ i in l, DecaysOn S M μ (a i ≠ 0) (glLength (a i)) fun p => vy i p - b i)
    (lx : LocTendsto (evP (N := N) (δ := δ) (h0 := h0) (hmono := hmono)) l (fun i p => vx i p - b i) fun c => (h₀ c).1) (ly : LocTendsto (evN (N := N) (δ := δ) (h0 := h0) (hmono := hmono)) l (fun i p => vy i p - b i) fun c => (h₀ c).2) :
    ∃ h : ι → (orbitSc N δ h0 hmono) 0, Tendsto h l (𝓝 h₀) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (a i ≠ 0 → p.1 < glLength (a i)) → vx i p = nodeLow β (a i) (b i) (h i) p ∧ vy i p = nodeUp β (a i) (b i) (h i) p := by
  obtain ⟨K, hK⟩ := exists_decaysOn_halfCut (N := N) hβ
  set R : ι → ℝ := fun i => glLength (a i) with hR
  have hDmono : ∀ {S M M' μ : ℝ} {b : Prop} {R : ℝ} {f : ℝ × ℝ → Tgt N}, M ≤ M' → DecaysOn S M μ b R f → DecaysOn S M' μ b R f := fun hM h =>
    ⟨h.smooth, h.periodic, fun j hj p h1 h2 => (h.bound j hj p h1 h2).trans (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le)⟩
  have hlong : ∀ ℓ, ∀ᶠ i in l, a i ≠ 0 → ℓ < R i := fun ℓ => ha.eventually (eventually_lt_glLength ℓ)
  have hloc : ∀ (F : ι → ℝ × ℝ → Tgt N) (ℓ : ℝ), ∀ᶠ i in l, ∀ p : ℝ × ℝ, p.1 ≤ ℓ → halfCut β (a i ≠ 0) (R i) (F i) p = F i p := fun F ℓ => by
    filter_upwards [hlong (2 * (ℓ + 1))] with i hi p hp
    unfold halfCut
    split_ifs with h1 h2
    · have := hi h1
      rw [splitCut_one hβ (by linarith), one_smul]
    · exact absurd (by have := hi h1; linarith) h2
    · rfl
  have hcut : ∀ {X : Type} [NormedAddCommGroup X] {ev : X → ℝ × ℝ → Tgt N}, HalfEv (δ 0) ev l → ∀ (F : ι → ℝ × ℝ → Tgt N) (k₀ : X), (∀ᶠ i in l, DecaysOn S M μ (a i ≠ 0) (R i) (F i)) → LocTendsto ev l F k₀ →
      ∃ k : ι → X, Tendsto k l (𝓝 k₀) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → ev (k i) p = halfCut β (a i ≠ 0) (R i) (F i) p := fun {X _ ev} hX F k₀ h1 h2 => by
    refine hX.conv hμ (S := S) (M := K * |M|) ?_ fun ℓ => ?_
    · filter_upwards [h1, hlong (2 * S)] with i h1 h2 using hK (abs_nonneg _) (fun h => by have := h2 h; linarith) (hDmono (le_abs_self _) h1)
    · obtain ⟨g, g₀, h3, h4, h5⟩ := h2 ℓ
      refine ⟨g, g₀, h3, ?_, h5⟩
      filter_upwards [h4, hloc F ℓ] with i h6 h7 p hp hp'
      rw [h6 p hp hp', h7 p hp']
  obtain ⟨hx, hx1, hx2⟩ := hcut (halfEv_pos N δ h0 hmono l) _ _ tx lx
  obtain ⟨hy, hy1, hy2⟩ := hcut (halfEv_neg N δ h0 hmono l) _ _ ty ly
  let h : ι → (orbitSc N δ h0 hmono) 0 := fun i c => (hx i c, hy i c)
  refine ⟨h, tendsto_pi_nhds.2 fun c => (tendsto_pi_nhds.1 hx1 c).prodMk_nhds (tendsto_pi_nhds.1 hy1 c), ?_⟩
  filter_upwards [hx2, hy2, rev, hlong 4] with i ex ey h2 h3 p hp hp'
  have exP : ∀ p : ℝ × ℝ, 0 ≤ p.1 → valP (h i) (upP p) = halfCut β (a i ≠ 0) (R i) (fun p => vx i p - b i) p := ex
  have eyN : ∀ p : ℝ × ℝ, 0 ≤ p.1 → valN (h i) (dnP p) = halfCut β (a i ≠ 0) (R i) (fun p => vy i p - b i) p := ey
  by_cases h4 : a i = 0
  · have h5 : ¬a i ≠ 0 := not_not.2 h4
    rw [nodeLow, nodeUp, if_pos h4, if_pos h4, nodeX, nodeY, exP p hp, eyN p hp, halfCut, halfCut, if_neg h5, if_neg h5, add_sub_cancel, add_sub_cancel]
    exact ⟨rfl, rfl⟩
  · have h5 := h3 h4
    have h6 : p.1 < R i := hp' h4
    have ht : (a i ≠ 0) = True := eq_true h4
    rw [ht] at exP eyN
    set q : ℝ × ℝ := (R i - p.1, glTwist (a i) - p.2) with hq
    have hq0 : 0 ≤ q.1 := by simp only [hq]; linarith
    have hqp : ((R i - q.1, glTwist (a i) - q.2) : ℝ × ℝ) = p := Prod.ext (sub_sub_cancel _ _) (sub_sub_cancel _ _)
    have hsum : p.1 + q.1 = R i := by simp only [hq]; ring
    rw [nodeLow, nodeUp, if_neg h4, if_neg h4]
    constructor
    · have h7 := halfCut_glue hβ (f := fun p => vx i p - b i) (f' := fun p => vy i p - b i) h5 hsum hp (fun h8 h9 => by rw [h2 h4 p h8 h9]) (b i) h6
      rw [nodeZ, nodeX, nodeY, exP p hp, eyN _ hq0]
      exact (h7.trans (add_sub_cancel _ _)).symm
    · have h7 := halfCut_glue hβ (f := fun p => vy i p - b i) (f' := fun p => vx i p - b i) h5 hsum hp (fun h8 h9 => by
        rw [h2 h4 q (by simp only [hq]; linarith) (by simp only [hq]; linarith)]; exact congrArg (fun p => vy i p - b i) hqp.symm) (b i) h6
      change _ = nodeZ β (a i) (b i) (h i) q
      rw [nodeZ, nodeX, nodeY, exP q hq0]
      have e1 : (glLength (a i) - q.1, glTwist (a i) - q.2) = p := hqp
      rw [e1, eyN p hp, add_comm]
      have e2 : -(q.1 - glLength (a i) / 2) = p.1 - R i / 2 := by change -(q.1 - R i / 2) = _; linarith
      have e3 : q.1 - glLength (a i) / 2 = -(p.1 - R i / 2) := by rw [← e2, neg_neg]
      rw [e2, e3]
      exact (h7.trans (add_sub_cancel _ _)).symm

end SFT
