import GWMemoir.P1Prop28
import GWMemoir.P1Inp36

/-!
# Limits of the glued objects of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, §2.4 and Theorem 3.22.
Let `C` be a chart on the chain `chain3` with `C.L = p1NLoc`, let `(a₁ⁿ, a₂ⁿ, x_n)` be points with
`0 < |a₁ⁿ|, |a₂ⁿ| < 1/2`, `‖x_n‖ ≤ R`, `(a₁ⁿ, a₂ⁿ) → (a₁, a₂)` and `x_n ⇀ x` weakly in `E_c`.  The
glued maps of type `11` with the marked points of `W_C(a₁ⁿ, a₂ⁿ)` have

* for `a₁ = a₂ = 0` the limit of type `00` at `x` (`p1pq_cor_00`);
* for `a₁ ≠ 0 = a₂` the limit of type `10` at `(a₁, x)` (`p1pq_cor_10`);
* for `a₁ = 0 ≠ a₂` the limit of type `01` at `(a₂, x)` (`p1pq_cor_01`);
* for `a₁, a₂ ≠ 0` a limit with one component (`p1pq_cor_11`).

## Main results

* `p1pq_chain_conv`: `exp_c(η_n) → exp_c(η)` continuously; `p1pq_markC`: the marked points;
* **`p1pq_cor_00`**, **`p1pq_cor_10`**, **`p1pq_cor_01`**, **`p1pq_cor_11`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

variable {l : Ultrafilter ℕ}

/-! ## 1. The sections of `E_c` -/

section Conv

variable {C : NTChart chain3 ntCentre3}

/-- **Weak limits in `E_c`.** -/
theorem p1pq_WL_ntEu (C : NTChart chain3 ntCentre3) (l : Ultrafilter ℕ) :
    P1pqWL l ((ntEuSc C) 0) :=
  p1pq_WL_sub (p1pq_WL_blocks (l := l) C.A C.δ C.h0 C.hmono)
    ((blocks C.A C.δ C.h0 C.hmono).levelSub (ntEu C) 0)
    ((blocks C.A C.δ C.h0 C.hmono).isClosed_levelSub (nt_isScSubspace_Eu C).isClosed 0)

/-- **`exp_c(η_n) → exp_c(η)` continuously** for `x_n ⇀ x`. -/
theorem p1pq_chain_conv {v : ℕ → (ntEuSc C) 0} {w : (ntEuSc C) 0} {R : ℝ} (hR : ∀ n, ‖v n‖ ≤ R)
    (hv : P1pqWk l v w) :
    P1pqU l (fun n => ntExp ntCentre3 p1NLoc (ntocEta C (v n)))
      (ntExp ntCentre3 p1NLoc (ntocEta C w)) := by
  intro y z hy
  let T : (ntEuSc C) 0 →L[ℝ] (blocks C.A C.δ C.h0 C.hmono) 0 :=
    ((blocks C.A C.δ C.h0 C.hmono).levelSub (ntEu C) 0).subtypeL
  have hTn : ∀ x, ‖T x‖ = ‖x‖ := fun _ => rfl
  have hT : ∀ x, IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (ntocEta C x) (T x) := fun x => (ntocEta_spec C x).2.2.1
  have hTw : ∀ f : (blocks C.A C.δ C.h0 C.hmono) 0 →L[ℝ] ℝ,
      Tendsto (fun n => f (T (v n))) l (𝓝 (f (T w))) := p1pq_wk_comp hv T
  have hRT : ∀ n, ‖T (v n)‖ ≤ R := fun n => (hTn _).trans_le (hR n)
  have hc : ∀ x, IsContSection ntCentre3.fold (ntocEta C x) := fun x => (ntocEta_spec C x).1
  clear_value T
  have h1 := p1pq_section_unif ntCentre3.contMDiff_fold.continuous C.hmono C.hδ0
    (fun n => hc (v n)) (fun n => hT (v n)) (hc w) (hT w) hRT hTw hy
  exact (contMDiff_p1NLocEx.continuous.tendsto _).comp h1

/-- Continuous convergence on the two spheres from that on each. -/
lemma p1pq_sum_conv {f g : ℕ → S2 → S2} {f₀ g₀ : S2 → S2} (hf : P1pqU l f f₀)
    (hg : P1pqU l g g₀) : P1pqU l (fun n => (Sum.elim (f n) (g n) : twoSpheres.S → S2))
      (Sum.elim f₀ g₀) := by
  intro x z hx
  rcases z with z | z
  · have h1 : Tendsto (fun n => Sum.elim id (fun _ => z) (x n)) l (𝓝 z) :=
      ((continuous_id.sumElim continuous_const : Continuous
        (Sum.elim id (fun _ => z) : S22 → S2)).tendsto (Sum.inl z)).comp hx
    have h2 : ∀ᶠ n in (l : Filter ℕ), x n ∈ range (Sum.inl : S2 → S22) :=
      hx.eventually (isOpen_range_inl.mem_nhds (mem_range_self z))
    refine (hf _ _ h1).congr' (h2.mono fun n hn => ?_)
    obtain ⟨y, hy⟩ := hn
    dsimp only
    rw [← hy]; rfl
  · have h1 : Tendsto (fun n => Sum.elim (fun _ => z) id (x n)) l (𝓝 z) :=
      ((continuous_const.sumElim continuous_id : Continuous
        (Sum.elim (fun _ => z) id : S22 → S2)).tendsto (Sum.inr z)).comp hx
    have h2 : ∀ᶠ n in (l : Filter ℕ), x n ∈ range (Sum.inr : S2 → S22) :=
      hx.eventually (isOpen_range_inr.mem_nhds (mem_range_self z))
    refine (hg _ _ h1).congr' (h2.mono fun n hn => ?_)
    obtain ⟨y, hy⟩ := hn
    dsimp only
    rw [← hy]; rfl

end Conv

/-! ## 2. The marked points -/

/-- **The marked points of the corner `τ_s`**: `s` lies on the middle ghost, the two others on the
last one. -/
lemma p1pq_labC (s : Fin 3) :
    ((∀ c₁ c₂, p1cdW c₁ c₂ (p1cdLab (p1cdTau s) s) = pt 0) ∧
      chain3.X.marked (p1cdLab (p1cdTau s) s) = NTSph.comp chain3.k 1 (pt 0) ∧
      (∀ c, p1cdZ10 c (p1cdLab (p1cdTau s) s) = Sum.inl (pt 0)) ∧
      ∀ c, p1cdZ01 c (p1cdLab (p1cdTau s) s) = Sum.inr (pt 0)) ∧
    ∀ i, i ≠ s → ∃ e : ℂ, e ≠ 0 ∧
      (∀ c₁ c₂, p1cdW c₁ c₂ (p1cdLab (p1cdTau s) i) = nodeU_chart.symm (e * c₂)) ∧
      chain3.X.marked (p1cdLab (p1cdTau s) i) = NTSph.comp chain3.k 2 (nodeU_chart.symm e⁻¹) ∧
      (∀ c, p1cdZ10 c (p1cdLab (p1cdTau s) i) = Sum.inr (nodeU_chart.symm e⁻¹)) ∧
      ∀ c, p1cdZ01 c (p1cdLab (p1cdTau s) i) = Sum.inr (nodeU_chart.symm (e * c)⁻¹) := by
  constructor
  · rw [p1cdLab_tau_self]
    exact ⟨fun _ _ => p1cd_pt0_eq.symm, rfl, fun _ => rfl, fun _ => rfl⟩
  · intro i hi
    have h2 : p1cdTau s i ≠ 2 := fun h => hi ((p1cdTau s).injective
      (h.trans (p1cdTau_self s).symm))
    rw [p1cdLab_apply]
    generalize p1cdTau s i = m at h2
    fin_cases m
    · refine ⟨1, one_ne_zero, fun _ c => ?_, ?_, fun _ => ?_, fun c => ?_⟩
      · rw [one_mul]; rfl
      · rw [inv_one, ← p1cd_pt0_eq]; rfl
      · rw [inv_one, ← p1cd_pt0_eq]; rfl
      · rw [one_mul, ← one_div]; rfl
    · have hI : (-Complex.I)⁻¹ = Complex.I := by rw [inv_neg, Complex.inv_I, neg_neg]
      refine ⟨-Complex.I, neg_ne_zero.2 Complex.I_ne_zero, fun _ c => rfl, ?_, fun _ => ?_,
        fun c => ?_⟩
      · rw [hI, ← p1cd_pt1_eq]; rfl
      · rw [hI, ← p1cd_pt1_eq]; rfl
      · rw [mul_inv, hI, ← div_eq_mul_inv]; rfl
    · exact absurd rfl h2

/-- The identity as a holomorphic automorphism of `S²`. -/
def p1pqIdAut : HolAutS2 where
  φ := id
  ψ := id
  smooth_φ := contMDiff_id
  smooth_ψ := contMDiff_id
  left _ := rfl
  right _ := rfl
  holo y v := by
    rw [mfderiv_id]
    rfl

/-! ## 3. The limits -/

section Cor

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc) (κ : p1Conf3) {β : ℝ → ℝ}
  (hβ : IsCutoff β) {a₁ a₂ : ℕ → ℂ} (ha0₁ : ∀ n, a₁ n ≠ 0) (hh₁ : ∀ n, ‖a₁ n‖ < 1 / 2)
  (ha0₂ : ∀ n, a₂ n ≠ 0) (hh₂ : ∀ n, ‖a₂ n‖ < 1 / 2)
  {v : ℕ → (ntEuSc C) 0} {w : (ntEuSc C) 0} {R : ℝ} (hv : ∀ n, ‖v n‖ ≤ R) (hvw : P1pqWk l v w)
  (huc : Continuous (ntExp ntCentre3 p1NLoc (ntocEta C w)))
  (hA0 : p1cgCmp (ntExp ntCentre3 p1NLoc (ntocEta C w)) 0 (pt 0) = pt 0)
  (hA1 : p1cgCmp (ntExp ntCentre3 p1NLoc (ntocEta C w)) 0 (pt 1) = pt 1)
  (s : Fin 3) {d : ℝ} {α : StableMap omS2 3 3 d}

local notation "u₀" => ntExp ntCentre3 p1NLoc (ntocEta C w)

/-- The maps of the sequence. -/
abbrev p1pqCorU (κ : p1Conf3) (β : ℝ → ℝ) (a₁ a₂ : ℕ → ℂ) (v : ℕ → (ntEuSc C) 0) (n : ℕ) :
    S2 → S2 := p1CMap11 C.L κ β (a₁ n) (a₂ n) (ntocEta C (v n))

/-- The marked points of the sequence. -/
abbrev p1pqCorW (s : Fin 3) (a₁ a₂ : ℕ → ℂ) (n : ℕ) : Fin 3 → S2 :=
  p1cdW (nodeSa_c (a₁ n)) (nodeSa_c (a₂ n)) ∘ p1cdLab (p1cdTau s)

include hL in
lemma p1pq_corU (n : ℕ) (z : S2) : p1pqCorU κ β a₁ a₂ v n z =
    p1Mob κ (p1cgGl11 (ntExp ntCentre3 p1NLoc (ntocEta C (v n))) β (a₁ n) (a₂ n)
      ((p1pqIdAut).φ z)) := by
  rw [p1pqCorU, hL]; rfl

lemma p1pq_cor_ghost {i : Fin (chain3.k + 1)} (hi : i ≠ 0) (z : S2) : p1cgCmp u₀ i z ≠ -pt 2 :=
  (p1cgAvoid_loc _).ghost i hi z

lemma p1pq_cor_match : p1cgCmp u₀ 0 (pt 2) = p1cgCmp u₀ 1 (pt 2) ∧
    p1cgCmp u₀ 1 (-pt 2) = p1cgCmp u₀ 2 (pt 2) :=
  p1cg_matching_nodes (p1cg_ntExp_matching p1NLoc (ntocEta_spec C w).2.1)

include hA0 hA1 in
lemma p1pq_cor_ne : ∃ z z', p1Mob κ (p1cgCmp u₀ 0 z) ≠ p1Mob κ (p1cgCmp u₀ 0 z') :=
  ⟨pt 0, pt 1, by
    rw [hA0, hA1, p1Mob_eval, p1Mob_eval]
    exact fun h => absurd (p1Pt_injective κ h) (by decide)⟩

/-- `c(a_n) → 0` for `a_n → 0`. -/
lemma p1pq_c_zero' {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun n => nodeSa_c (a n)) l (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 (p1pq_c_zero ha0 ha)

lemma p1pq_chi_symm_tendsto {x : ℕ → ℂ} {y : ℂ} (h : Tendsto x l (𝓝 y)) :
    Tendsto (fun n => nodeU_chart.symm (x n)) l (𝓝 (nodeU_chart.symm y)) :=
  (p1pq_continuous_chi_symm.tendsto y).comp h

lemma p1pq_inv_inj {e e' : ℂ} (h : nodeU_chart.symm e⁻¹ = nodeU_chart.symm e'⁻¹) : e = e' :=
  inv_injective (p1cd_chi_symm_inj h)

include hL hβ ha0₁ ha0₂ hh₂ hv hvw huc hA0 hA1 in
/-- **The limit for `a₁, a₂ → 0`** is the object of type `00`. -/
theorem p1pq_cor_00 (h₁ : Tendsto a₁ l (𝓝 0)) (h₂ : Tendsto a₂ l (𝓝 0))
    (hd : α.dom = chain3Dom (p1cdTau s)) (hu : HEq α.u (p1CMapE00 C κ w)) :
    P1pqNod l (p1pqCorU κ β a₁ a₂ v) (p1pqCorW s a₁ a₂) α := by
  obtain ⟨⟨hs, hs00, -, -⟩, hi⟩ := p1pq_labC s
  choose! e he0 hW h00 h10 h01 using hi
  have hc1 := p1pq_c_zero' ha0₁ h₁
  have hc2 := p1pq_c_zero' ha0₂ h₂
  have hwi : ∀ i, i ≠ s → ∀ n, p1pqCorW s a₁ a₂ n i =
      nodeU_chart.symm (e i * nodeSa_c (a₂ n)) := fun i hi n => hW i hi _ _
  have hws : ∀ n, p1pqCorW s a₁ a₂ n s = nodeU_chart.symm 1 := fun n =>
    (hs _ _).trans p1cd_pt0_eq
  have hinj : Injective fun i => if i = s then pt 2 else nodeU_chart.symm (e i)⁻¹ := by
    intro i i' h
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · exact absurd h.symm (p1cd_chi_symm_ne_pt2 (inv_ne_zero (he0 i' h2)))
    · exact absurd h (p1cd_chi_symm_ne_pt2 (inv_ne_zero (he0 i h1)))
    · have h3 := (h00 i h1).trans ((congrArg _ h).trans (h00 i' h2).symm)
      exact (p1cdLab (p1cdTau s)).injective (chain3.X.marked.injective h3)
  have hmB : ∀ i, i ≠ s → Tendsto (fun n => gwIso_R (p1pqCorW s a₁ a₂ n i)) l (𝓝 (-pt 2)) := by
    intro i hi
    rw [p1pq_R_tendsto, gwIso_R_neg_pt2]
    simp only [hwi i hi]
    have := p1pq_chi_symm_tendsto (hc2.const_mul (e i))
    rwa [mul_zero, nodeSa_chi_symm_zero] at this
  let P : P1pqT2 l (p1pqCorU κ β a₁ a₂ v) (p1pqCorW s a₁ a₂) :=
    p1pqT2Of hβ ha0₁ ha0₂ hh₂ h₁ (p1pq_chain_conv hv hvw) huc p1pq_cor_match.1
      p1pq_cor_match.2 (p1pq_cor_ghost (by decide)) (p1pq_cor_ghost (by decide))
      (contMDiff_p1Mob_left κ).continuous (fun _ => p1pqIdAut) (p1pq_corU hL κ)
      (p1pq_cor_ne κ hA0 hA1) h₂ s (pt 0)
      ⟨p1cd_pt02, by rw [p1cd_pt0_eq]; exact nodeSa_chi_symm_ne _⟩
      (fun i => if i = s then pt 2 else nodeU_chart.symm (e i)⁻¹) hinj (if_pos rfl)
      (fun i => by
        change Tendsto (fun n => p1cgSc (a₁ n) (p1pqCorW s a₁ a₂ n i)) l (𝓝 (pt 2))
        by_cases hi : i = s
        · subst hi
          simp only [hws, p1cgSc_chi]
          have := p1pq_chi_symm_tendsto (hc1.mul_const (1 : ℂ))
          rwa [zero_mul, nodeSa_chi_symm_zero] at this
        · simp only [hwi i hi, p1cgSc_chi]
          have := p1pq_chi_symm_tendsto (hc1.mul (hc2.const_mul (e i)))
          rwa [zero_mul, nodeSa_chi_symm_zero] at this)
      (by
        change Tendsto (fun n => gwIso_R (p1pqCorW s a₁ a₂ n s)) l (𝓝 (pt 0))
        refine tendsto_const_nhds.congr fun n => ?_
        rw [hws, p1cg_R_chi one_ne_zero, inv_one, ← p1cd_pt0_eq])
      hmB
      (fun i => by
        change Tendsto (fun n => p1cgTheta (a₂ n) (p1pqCorW s a₁ a₂ n i)) l _
        by_cases hi : i = s
        · subst hi
          rw [if_pos rfl]
          simp only [hws, p1cgTheta_chi _ one_ne_zero, div_one]
          have := p1pq_chi_symm_tendsto hc2
          rwa [nodeSa_chi_symm_zero] at this
        · rw [if_neg hi]
          refine tendsto_const_nhds.congr fun n => ?_
          rw [hwi i hi, p1cgTheta_chi _ (mul_ne_zero (he0 i hi) (nodeSa_c_ne_zero _)),
            div_mul_cancel_right₀ (nodeSa_c_ne_zero _)])
  refine Or.inr ⟨P, ⟨fun i => chain3.X.marked (p1cdLab (p1cdTau s) i),
    chain3.X.marked.injective.comp (p1cdLab (p1cdTau s)).injective,
    fun i => chain3.X.marked_not_nodal _, p1CMapE00 C κ w, hd, hu, fun i x => ?_, ?_,
    fun i hi => ?_⟩, rfl, rfl⟩
  · change p1CMap00 C.L κ (ntocEta C w) _ = _
    rw [hL]; rfl
  · refine hs00.trans (congrArg _ ?_)
    exact (if_pos rfl).symm
  · refine (h00 i hi).trans (congrArg _ ?_)
    exact (if_neg hi).symm

lemma p1pq_small_half {a : ℂ} (ha : a ≠ 0) (hah : ‖a‖ < 1 / 2) :
    Real.exp (-Real.pi * glLength a) < 1 / 2 := p1cg_exp_lt_half ha hah

lemma p1pq_cor_main {y : S2} (hy : y ≠ -pt 2) (h : ‖nodeU_chart y‖ < 1 / 2) :
    p1cgCmp u₀ 0 y ≠ -pt 2 := (p1cgAvoid_loc _).main y hy h

include hβ ha0₁ hv hvw in
/-- **The maps of type `10` converge** for `a₁ⁿ → a ≠ 0`. -/
lemma p1pq_cor_conv10 {a : ℂ} (ha : a ≠ 0) (hah : ‖a‖ < 1 / 2) (h₁ : Tendsto a₁ l (𝓝 a)) :
    P1pqU l (fun n => p1cgGl10 (ntExp ntCentre3 p1NLoc (ntocEta C (v n))) β (a₁ n))
      (p1cgGl10 u₀ β a) := by
  have hu := p1pq_chain_conv hv hvw
  refine p1pq_sum_conv ?_ fun y z hy => p1pq_cmp_tendsto hu 2 hy
  have hW : P1pqU l (fun n => p1cgW1 (ntExp ntCentre3 p1NLoc (ntocEta C (v n)))) (p1cgW1 u₀) :=
    p1pq_sum_conv (fun y z hy => p1pq_cmp_tendsto hu 0 hy) fun y z hy => p1pq_cmp_tendsto hu 1 hy
  have hG := p1pq_gl_fixed hβ ha h₁ ha0₁ hW (p1pq_small_half ha hah)
    (fun y hy h => p1pq_cor_main hy h) (fun z => p1pq_cor_ghost (by decide) z)
  exact fun y z hy => hG _ _ (p1pq_Sc_tendsto ha h₁ ha0₁ hy)

include hL hβ ha0₁ ha0₂ hv hvw huc hA0 hA1 in
/-- **The limit for `a₁ → a ≠ 0`, `a₂ → 0`** is the object of type `10` at `(a, x')`, for every
`x'` with the glued map of `x`. -/
theorem p1pq_cor_10 {a : ℂ} (ha : a ≠ 0) (hah : ‖a‖ < 1 / 2) (h₁ : Tendsto a₁ l (𝓝 a))
    (h₂ : Tendsto a₂ l (𝓝 0)) {w' : (ntEuSc C) 0}
    (hw' : ∀ t, p1cgGl10 (ntExp ntCentre3 p1NLoc (ntocEta C w')) β a t = p1cgGl10 u₀ β a t)
    (hd : α.dom = p1CDom10F (p1cdTau s) a ha hah) (hu : HEq α.u (p1CMapE10 C κ β a w')) :
    P1pqNod l (p1pqCorU κ β a₁ a₂ v) (p1pqCorW s a₁ a₂) α := by
  obtain ⟨⟨hs, -, hs10, -⟩, hi⟩ := p1pq_labC s
  choose! e he0 hW h00 h10 h01 using hi
  have hc2 := p1pq_c_zero' ha0₂ h₂
  have hwi : ∀ i, i ≠ s → ∀ n, p1pqCorW s a₁ a₂ n i =
      nodeU_chart.symm (e i * nodeSa_c (a₂ n)) := fun i hi n => hW i hi _ _
  have hws : ∀ n, p1pqCorW s a₁ a₂ n s = nodeU_chart.symm 1 := fun n =>
    (hs _ _).trans p1cd_pt0_eq
  set lA : Fin 3 → S2 := fun i => if i = s then pt 0 else pt 2 with hlA
  set lG : Fin 3 → S2 := fun i => if i = s then pt 2 else nodeU_chart.symm (e i)⁻¹ with hlG
  have hinj : Injective lG := by
    intro i i' h
    simp only [hlG] at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · exact absurd h.symm (p1cd_chi_symm_ne_pt2 (inv_ne_zero (he0 i' h2)))
    · exact absurd h (p1cd_chi_symm_ne_pt2 (inv_ne_zero (he0 i h1)))
    · have h3 := (h00 i h1).trans ((congrArg _ h).trans (h00 i' h2).symm)
      exact (p1cdLab (p1cdTau s)).injective (chain3.X.marked.injective h3)
  have hside : ∀ i, (lA i = pt 2 ∧ lG i ≠ pt 2) ∨ (lA i ≠ pt 2 ∧ lG i = pt 2) := by
    intro i
    by_cases hi : i = s
    · right; simp only [hlA, hlG, if_pos hi]; exact ⟨p1cd_pt02, trivial⟩
    · left; simp only [hlA, hlG, if_neg hi]
      exact ⟨trivial, p1cd_chi_symm_ne_pt2 (inv_ne_zero (he0 i hi))⟩
  have hne : ∃ z z', p1Mob κ (p1cgGl10 u₀ β a (Sum.inl z)) ≠
      p1Mob κ (p1cgGl10 u₀ β a (Sum.inl z')) := by
    have key : ∀ x : ℂ, ‖x‖ = 1 → p1cgGl10 u₀ β a (Sum.inl (nodeU_chart.symm (x / nodeSa_c a))) =
        p1cgCmp u₀ 0 (nodeU_chart.symm x) := fun x hx => by
      have e : p1cgSc a (nodeU_chart.symm (x / nodeSa_c a)) = nodeU_chart.symm x := by
        rw [p1cgSc_chi, mul_div_cancel₀ _ (nodeSa_c_ne_zero _)]
      rw [p1cg10_far _ hβ a (Or.inr ?_), e]
      rw [e, nodeSa_chi_chi_symm, hx]
      exact (p1cg_exp_lt_one ha hah).le
    refine ⟨nodeU_chart.symm (1 / nodeSa_c a), nodeU_chart.symm (Complex.I / nodeSa_c a), ?_⟩
    rw [key 1 norm_one, key Complex.I Complex.norm_I, ← p1cd_pt0_eq, ← p1cd_pt1_eq,
      hA0, hA1, p1Mob_eval, p1Mob_eval]
    exact fun h => absurd (p1Pt_injective κ h) (by decide)
  let P : P1pqT1 l (p1pqCorU κ β a₁ a₂ v) (p1pqCorW s a₁ a₂) :=
    p1pqT1Of hβ ha0₂ h₂ (p1pq_cor_conv10 hβ ha0₁ hv hvw ha hah h₁)
      (p1cg10_continuous huc hβ (p1cgAvoid_loc _) (p1pq_small_half ha hah))
      (p1cg10_matching _ hβ a (p1pq_cor_ghost (by decide) _) p1pq_cor_match.2)
      (fun z => p1pq_cor_ghost (by decide) z) (contMDiff_p1Mob_left κ).continuous
      (fun _ => p1pqIdAut) (p1pq_corU hL κ) lA lG
      (fun i => by
        change Tendsto (fun n => p1pqCorW s a₁ a₂ n i) l _
        by_cases hi : i = s
        · simp only [hlA, hi, if_true, hws, ← p1cd_pt0_eq]; exact tendsto_const_nhds
        · simp only [hlA, if_neg hi, hwi i hi]
          have := p1pq_chi_symm_tendsto (hc2.const_mul (e i))
          rwa [mul_zero, nodeSa_chi_symm_zero] at this)
      (fun i => by
        change Tendsto (fun n => p1cgTheta (a₂ n) (p1pqCorW s a₁ a₂ n i)) l _
        by_cases hi : i = s
        · simp only [hlG, hi, if_true, hws, p1cgTheta_chi _ one_ne_zero, div_one]
          have := p1pq_chi_symm_tendsto hc2
          rwa [nodeSa_chi_symm_zero] at this
        · simp only [hlG, if_neg hi]
          refine tendsto_const_nhds.congr fun n => ?_
          rw [hwi i hi, p1cgTheta_chi _ (mul_ne_zero (he0 i hi) (nodeSa_c_ne_zero _)),
            div_mul_cancel_right₀ (nodeSa_c_ne_zero _)])
      hinj hside hne
  have hadm := p1cdAdm10 (p1cdPar_c ha hah)
  refine Or.inl ⟨P, fun i => p1cdZ10 (nodeSa_c a) (p1cdLab (p1cdTau s) i),
    hadm.inj.comp (p1cdLab (p1cdTau s)).injective, fun i => hadm.not_nodal _, hd,
    hu.trans (heq_of_eq ?_), fun i => ?_⟩
  · funext x
    change p1CMap10 C.L κ β a (ntocEta C w') x = _
    rw [hL]
    change p1Mob κ (p1cgGl10 _ β a x) = _
    rw [hw']
    rcases x with x | x <;> rfl
  · change (lA i = pt 2 ∧ _ = Sum.inr (lG i)) ∨ (lG i = pt 2 ∧ _ = Sum.inl (lA i))
    by_cases hi : i = s
    · right; simp only [hlA, hlG, if_pos hi]
      exact ⟨trivial, by rw [hi]; exact hs10 _⟩
    · left; simp only [hlA, hlG, if_neg hi]
      exact ⟨trivial, h10 i hi _⟩

include hL hβ ha0₁ ha0₂ hh₂ hv hvw huc hA0 hA1 in
/-- **The limit for `a₁ → 0`, `a₂ → a ≠ 0`** is the object of type `01` at `(a, x')`, for every
`x'` with the glued map of `x`. -/
theorem p1pq_cor_01 {a : ℂ} (ha : a ≠ 0) (hah : ‖a‖ < 1 / 2) (h₁ : Tendsto a₁ l (𝓝 0))
    (h₂ : Tendsto a₂ l (𝓝 a)) {w' : (ntEuSc C) 0}
    (hw' : ∀ t, p1cgGl01 (ntExp ntCentre3 p1NLoc (ntocEta C w')) β a t = p1cgGl01 u₀ β a t)
    (hd : α.dom = p1CDom01F (p1cdTau s) a ha hah) (hu : HEq α.u (p1CMapE01 C κ β a w')) :
    P1pqNod l (p1pqCorU κ β a₁ a₂ v) (p1pqCorW s a₁ a₂) α := by
  obtain ⟨⟨hs, -, -, hs01⟩, hi⟩ := p1pq_labC s
  choose! e he0 hW h00 h10 h01 using hi
  have hc1 := p1pq_c_zero' ha0₁ h₁
  have hc2 := p1pq_c_tendsto ha h₂ ha0₂
  have hca := nodeSa_c_ne_zero a
  have hwi : ∀ i, i ≠ s → ∀ n, p1pqCorW s a₁ a₂ n i =
      nodeU_chart.symm (e i * nodeSa_c (a₂ n)) := fun i hi n => hW i hi _ _
  have hws : ∀ n, p1pqCorW s a₁ a₂ n s = nodeU_chart.symm 1 := fun n =>
    (hs _ _).trans p1cd_pt0_eq
  set lG : Fin 3 → S2 := fun i => if i = s then pt 0 else
    nodeU_chart.symm (e i * nodeSa_c a)⁻¹ with hlG
  have hadm := p1cdAdm01 (p1cdPar_c ha hah)
  have hZ : ∀ i, p1cdZ01 (nodeSa_c a) (p1cdLab (p1cdTau s) i) = Sum.inr (lG i) := by
    intro i
    by_cases hi : i = s
    · simp only [hlG, if_pos hi]; rw [hi]; exact hs01 _
    · simp only [hlG, if_neg hi]; exact h01 i hi _
  have hinj : Injective lG := fun i i' h =>
    (p1cdLab (p1cdTau s)).injective (hadm.inj ((hZ i).trans ((congrArg _ h).trans (hZ i').symm)))
  have hGne : ∀ i, lG i ≠ pt 2 := fun i => by
    by_cases hi : i = s
    · simp only [hlG, if_pos hi]; exact p1cd_pt02
    · simp only [hlG, if_neg hi]
      exact p1cd_chi_symm_ne_pt2 (inv_ne_zero (mul_ne_zero (he0 i hi) hca))
  let P : P1pqT1 l (p1pqCorU κ β a₁ a₂ v) (p1pqCorW s a₁ a₂) :=
    p1pqT01Of hβ ha0₁ ha0₂ hh₂ h₁ (p1pq_chain_conv hv hvw) huc p1pq_cor_match.1
      (p1pq_cor_ghost (by decide)) (p1pq_cor_ghost (by decide))
      (contMDiff_p1Mob_left κ).continuous (fun _ => p1pqIdAut) (p1pq_corU hL κ)
      (p1pq_cor_ne κ hA0 hA1) ha hah h₂ (fun _ => pt 2) lG
      (fun i => by
        change Tendsto (fun n => p1cgSc (a₁ n) (p1pqCorW s a₁ a₂ n i)) l (𝓝 (pt 2))
        by_cases hi : i = s
        · subst hi
          simp only [hws, p1cgSc_chi]
          have := p1pq_chi_symm_tendsto (hc1.mul_const (1 : ℂ))
          rwa [zero_mul, nodeSa_chi_symm_zero] at this
        · simp only [hwi i hi, p1cgSc_chi]
          have := p1pq_chi_symm_tendsto (hc1.mul (hc2.const_mul (e i)))
          rwa [zero_mul, nodeSa_chi_symm_zero] at this)
      (fun i => by
        change Tendsto (fun n => gwIso_R (p1pqCorW s a₁ a₂ n i)) l (𝓝 (lG i))
        by_cases hi : i = s
        · simp only [hlG, if_pos hi]
          refine tendsto_const_nhds.congr fun n => ?_
          rw [hi, hws, p1cg_R_chi one_ne_zero, inv_one, ← p1cd_pt0_eq]
        · simp only [hlG, if_neg hi]
          refine (p1pq_chi_symm_tendsto ((hc2.const_mul (e i)).inv₀
            (mul_ne_zero (he0 i hi) hca))).congr fun n => ?_
          rw [hwi i hi, p1cg_R_chi (mul_ne_zero (he0 i hi) (nodeSa_c_ne_zero _))])
      hinj (fun i => Or.inl ⟨rfl, hGne i⟩)
  refine Or.inl ⟨P, fun i => p1cdZ01 (nodeSa_c a) (p1cdLab (p1cdTau s) i),
    hadm.inj.comp (p1cdLab (p1cdTau s)).injective, fun i => hadm.not_nodal _, hd,
    hu.trans (heq_of_eq ?_), fun i => Or.inl ⟨rfl, hZ i⟩⟩
  funext x
  change p1CMap01 C.L κ β a (ntocEta C w') x = _
  rw [hL]
  change p1Mob κ (p1cgGl01 _ β a x) = _
  rw [hw']
  rcases x with x | x <;> rfl

include hL hβ ha0₁ ha0₂ hv hvw huc in
/-- **For `a₁ → a ≠ 0`, `a₂ → b ≠ 0` there is a limit with one component.** -/
theorem p1pq_cor_11 {a b : ℂ} (ha : a ≠ 0) (hah : ‖a‖ < 1 / 2) (hb : b ≠ 0) (hbh : ‖b‖ < 1 / 2)
    (h₁ : Tendsto a₁ l (𝓝 a)) (h₂ : Tendsto a₂ l (𝓝 b)) :
    Nonempty (P1pqT0 l (p1pqCorU κ β a₁ a₂ v) (p1pqCorW s a₁ a₂)) := by
  have hg := (contMDiff_p1Mob_left κ).continuous
  have hin : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ < 1 → p1cgGl10 u₀ β a (Sum.inl y) ≠ -pt 2 :=
    fun y hy h => by
      rw [p1cg10_inner _ hβ ha hah hy h.le (p1pq_cor_ghost (by decide) _)]
      exact p1pq_cor_ghost (by decide) _
  have hconv := p1pq_gl_fixed hβ hb h₂ ha0₂ (p1pq_cor_conv10 hβ ha0₁ hv hvw ha hah h₁)
    (p1cg_exp_lt_one hb hbh) hin (fun z => p1pq_cor_ghost (by decide) z)
  refine ⟨p1pqT0OfU (fun _ => p1pqIdAut)
    (V := fun n y => p1Mob κ (p1cgGl11 (ntExp ntCentre3 p1NLoc (ntocEta C (v n))) β (a₁ n)
      (a₂ n) y)) (v := fun y => p1Mob κ (p1cgGl11 u₀ β a b y)) (p1pq_corU hL κ)
    (fun y z hy => (hg.tendsto _).comp (hconv y z hy))
    (hg.comp (p1cg11_continuous huc hβ ha hah hb hbh (p1cgAvoid_loc _) (p1pq_small_half ha hah)))
    (p1cdW (nodeSa_c a) (nodeSa_c b) ∘ p1cdLab (p1cdTau s)) (fun i => ?_)
    ((p1cdW_injective (p1cdPar_c ha hah) (p1cdPar_c hb hbh)).comp
      (p1cdLab (p1cdTau s)).injective)⟩
  change Tendsto (fun n => p1pqCorW s a₁ a₂ n i) l _
  obtain ⟨⟨hs, -⟩, hi⟩ := p1pq_labC s
  by_cases h : i = s
  · subst h
    simp only [comp_apply, hs]; exact tendsto_const_nhds
  · obtain ⟨e, -, hW, -⟩ := hi i h
    simp only [comp_apply, hW]
    exact p1pq_chi_symm_tendsto ((p1pq_c_tendsto hb h₂ ha0₂).const_mul e)

end Cor

end GWMemoir
