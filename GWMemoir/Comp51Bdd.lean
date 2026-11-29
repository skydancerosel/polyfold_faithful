import GWMemoir.Comp51Op

/-!
# Theorem 5.1, part 3: coefficients with bounded derivatives, locally uniformly in the parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, proof of
Theorem 5.1: (5.14) (`|D^β r(a,v)| ≤ C` on the half-cylinder for `|β| ≤ 3 + m`) and the remark
after (5.20) that the estimates hold with the same constants for `(a, v)` near `(a₀, v₀)`.

`c51_Bdd B G`: every derivative of `G : P × ℝ² → E` (jointly in the parameter and the point) is
bounded on `U × ℝ²` for a neighbourhood `U` of every `p₀ ∈ B`.  The class is closed under the
operations producing the coefficients of the chain-rule terms and of the derivative in the
parameter:

* `c51_Bdd.mul`, `c51_Bdd.clm_comp`, `c51_Bdd.apply`, `c51_Bdd.fderiv`;
* `c51_Bdd.dirX`: the derivative in the point in a direction `w`;
* `c51_Bdd.lift`: `((p, q), x) ↦ G(p, x)` on `B × P`;
* `c51_Bdd.dirP`: `((p, q), x) ↦ ∂_p G(p, x) q` on `B × P`;
* `c51_PBdd.pterms`: the coefficients of `rp255_pterms Ψ L i j` are in the class if those of `L`
  are and `DΨ` is.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Reparam255 (PTerm rp255_pstep rp255_pterms rp255_pL0 rp255_dP rp255_dΨ
  rp255_b1 rp255_b2 rp255_b3 rp255_Ψ1 rp255_contDiff_fderiv_snd rp255_contDiff_fderiv_snd_vec
  rp255_contDiff_dPar rp255_contDiff_base)

noncomputable section

namespace GWMemoir.Comp51

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

lemma le_inf_nat (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ (((⊤ : ℕ∞)) : WithTop ℕ∞) := by
  exact_mod_cast le_top

/-! ## 1. The class -/

/-- **All derivatives bounded, locally uniformly in the parameter.** -/
def c51_Bdd (B : Set P) (G : P × (ℝ × ℝ) → E) : Prop :=
  ∀ n : ℕ, ∀ p₀ ∈ B, ∃ C, ∀ᶠ p in 𝓝 p₀, ∀ x, ‖iteratedFDeriv ℝ n G (p, x)‖ ≤ C

lemma c51_Bdd.upTo {B : Set P} {G : P × (ℝ × ℝ) → E} (h : c51_Bdd B G) (n : ℕ) {p₀ : P}
    (hp₀ : p₀ ∈ B) : ∃ C, ∀ᶠ p in 𝓝 p₀, ∀ x, ∀ i ≤ n, ‖iteratedFDeriv ℝ i G (p, x)‖ ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := h 0 p₀ hp₀
    exact ⟨C, hC.mono fun p hp x i hi => by rw [Nat.le_zero.1 hi]; exact hp x⟩
  | succ n ih =>
    obtain ⟨C₁, h₁⟩ := ih
    obtain ⟨C₂, h₂⟩ := h (n + 1) p₀ hp₀
    refine ⟨max C₁ C₂, (h₁.and h₂).mono fun p hp x i hi => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with hi' | hi'
    · exact (hp.1 x i (by omega)).trans (le_max_left _ _)
    · rw [show i = n + 1 by omega]; exact (hp.2 x).trans (le_max_right _ _)

lemma c51_Bdd.bound0 {B : Set P} {G : P × (ℝ × ℝ) → E} (h : c51_Bdd B G) {p₀ : P}
    (hp₀ : p₀ ∈ B) : ∃ C, ∀ᶠ p in 𝓝 p₀, ∀ x, ‖G (p, x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := h 0 p₀ hp₀
  exact ⟨C, hC.mono fun p hp x => by simpa using hp x⟩

lemma c51_Bdd.mul {B : Set P} {G H : P × (ℝ × ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
    (hH : ContDiff ℝ ∞ H) (hG' : c51_Bdd B G) (hH' : c51_Bdd B H) :
    c51_Bdd B (fun z => G z * H z) := by
  intro n p₀ hp₀
  obtain ⟨C₁, h₁⟩ := hG'.upTo n hp₀
  obtain ⟨C₂, h₂⟩ := hH'.upTo n hp₀
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C₁ * C₂, (h₁.and h₂).mono
    fun p hp x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hG hH (p, x) (le_inf_nat n)).trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have a1 := hp.1 x i hi'
  have a2 := hp.2 x (n - i) (Nat.sub_le n i)
  have c1 : 0 ≤ C₁ := (norm_nonneg _).trans a1
  gcongr

lemma c51_Bdd.clm_comp {B : Set P} {G : P × (ℝ × ℝ) → E} (hG : ContDiff ℝ ∞ G)
    (h : c51_Bdd B G) (L : E →L[ℝ] F) : c51_Bdd B (fun z => L (G z)) := by
  intro n p₀ hp₀
  obtain ⟨C, hC⟩ := h n p₀ hp₀
  refine ⟨‖L‖ * C, hC.mono fun p hp x => ?_⟩
  refine (L.norm_iteratedFDeriv_comp_left (f := G) hG.contDiffAt (le_inf_nat n)).trans ?_
  exact mul_le_mul_of_nonneg_left (hp x) (norm_nonneg _)

lemma c51_Bdd.apply {B : Set P} {G : P × (ℝ × ℝ) → E →L[ℝ] F} (hG : ContDiff ℝ ∞ G)
    (h : c51_Bdd B G) (v : E) : c51_Bdd B (fun z => G z v) := by
  intro n p₀ hp₀
  obtain ⟨C, hC⟩ := h n p₀ hp₀
  refine ⟨‖v‖ * C, hC.mono fun p hp x => ?_⟩
  refine (norm_iteratedFDeriv_clm_apply_const (f := G) hG.contDiffAt (le_inf_nat n)).trans ?_
  exact mul_le_mul_of_nonneg_left (hp x) (norm_nonneg _)

lemma c51_Bdd.fderiv {B : Set P} {G : P × (ℝ × ℝ) → E} (h : c51_Bdd B G) :
    c51_Bdd B (fun z => fderiv ℝ G z) := by
  intro n p₀ hp₀
  obtain ⟨C, hC⟩ := h (n + 1) p₀ hp₀
  refine ⟨C, hC.mono fun p hp x => ?_⟩
  rw [show (fun z => _root_.fderiv ℝ G z) = _root_.fderiv ℝ G from rfl, norm_iteratedFDeriv_fderiv]
  exact hp x

/-! ## 2. Derivatives in the point and in the parameter -/

lemma c51_fderiv_slice {G : P × (ℝ × ℝ) → E} (hG : ContDiff ℝ ∞ G) (z : P × (ℝ × ℝ))
    (w : ℝ × ℝ) : _root_.fderiv ℝ (fun y => G (z.1, y)) z.2 w = _root_.fderiv ℝ G z (0, w) := by
  have hd : HasFDerivAt (fun y : ℝ × ℝ => ((z.1, y) : P × (ℝ × ℝ)))
      (ContinuousLinearMap.inr ℝ P (ℝ × ℝ)) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hG' : HasFDerivAt G (_root_.fderiv ℝ G z) (z.1, z.2) :=
    ((hG.differentiable (by simp)) z).hasFDerivAt
  exact congrArg (fun T => T w) (hG'.comp z.2 hd).fderiv

lemma c51_fderiv_par {G : P × (ℝ × ℝ) → E} (hG : ContDiff ℝ ∞ G) (p q : P) (x : ℝ × ℝ) :
    _root_.fderiv ℝ (fun p' => G (p', x)) p q = _root_.fderiv ℝ G (p, x) (q, 0) := by
  have hd : HasFDerivAt (fun p' : P => ((p', x) : P × (ℝ × ℝ)))
      (ContinuousLinearMap.inl ℝ P (ℝ × ℝ)) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const x p)
  have hG' : HasFDerivAt G (_root_.fderiv ℝ G (p, x)) (p, x) :=
    ((hG.differentiable (by simp)) (p, x)).hasFDerivAt
  exact congrArg (fun T => T q) (hG'.comp p hd).fderiv

lemma contDiff_fderiv_inf {G : P × (ℝ × ℝ) → E} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (_root_.fderiv ℝ G) :=
  hG.fderiv_right (m := ∞) le_rfl

/-- The derivative in the point in a direction `w`. -/
lemma c51_Bdd.dirX {B : Set P} {G : P × (ℝ × ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (h : c51_Bdd B G)
    (w : ℝ × ℝ) : c51_Bdd B (fun z => _root_.fderiv ℝ (fun y => G (z.1, y)) z.2 w) := by
  have e : (fun z : P × (ℝ × ℝ) => _root_.fderiv ℝ (fun y => G (z.1, y)) z.2 w) =
      fun z => _root_.fderiv ℝ G z (0, w) := funext fun z => c51_fderiv_slice hG z w
  rw [e]
  exact h.fderiv.apply (contDiff_fderiv_inf hG) _

/-- The components of `D_x Ψ · w`. -/
lemma c51_Bdd.dirX_vec {B : Set P} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (h : c51_Bdd B (fun z => _root_.fderiv ℝ Ψ z)) (w : ℝ × ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) :
    c51_Bdd B (fun z => L (_root_.fderiv ℝ (fun y => Ψ (z.1, y)) z.2 w)) := by
  have e : (fun z : P × (ℝ × ℝ) => L (_root_.fderiv ℝ (fun y => Ψ (z.1, y)) z.2 w)) =
      fun z => L (_root_.fderiv ℝ Ψ z (0, w)) := funext fun z => by rw [c51_fderiv_slice hΨ z w]
  rw [e]
  exact (h.apply (contDiff_fderiv_inf hΨ) _).clm_comp
    ((contDiff_fderiv_inf hΨ).clm_apply contDiff_const) L

/-- The projection `((p, q), x) ↦ (p, x)`. -/
def c51_π : (P × P) × (ℝ × ℝ) →L[ℝ] P × (ℝ × ℝ) :=
  ((ContinuousLinearMap.fst ℝ P P).comp (ContinuousLinearMap.fst ℝ (P × P) (ℝ × ℝ))).prod
    (ContinuousLinearMap.snd ℝ (P × P) (ℝ × ℝ))

@[simp] lemma c51_π_apply (z : (P × P) × (ℝ × ℝ)) : c51_π z = (z.1.1, z.2) := rfl

/-- `((p, q), x) ↦ (q, 0)`. -/
def c51_ι : (P × P) × (ℝ × ℝ) →L[ℝ] P × (ℝ × ℝ) :=
  ((ContinuousLinearMap.snd ℝ P P).comp (ContinuousLinearMap.fst ℝ (P × P) (ℝ × ℝ))).prod 0

@[simp] lemma c51_ι_apply (z : (P × P) × (ℝ × ℝ)) : c51_ι z = (z.1.2, 0) := rfl

lemma c51_eventually_fst {B : Set P} {Q : P → Prop} {z₀ : P × P} (hz₀ : z₀ ∈ B ×ˢ (univ : Set P))
    (h : ∀ p₀ ∈ B, ∀ᶠ p in 𝓝 p₀, Q p) : ∀ᶠ z : P × P in 𝓝 z₀, Q z.1 :=
  (continuous_fst.tendsto z₀).eventually (h z₀.1 hz₀.1)

/-- **Lifting to `B × P`**: `((p, q), x) ↦ G(p, x)`. -/
lemma c51_Bdd.lift {B : Set P} {G : P × (ℝ × ℝ) → E} (hG : ContDiff ℝ ∞ G) (h : c51_Bdd B G) :
    c51_Bdd (B ×ˢ (univ : Set P)) (fun z : (P × P) × (ℝ × ℝ) => G (z.1.1, z.2)) := by
  intro n z₀ hz₀
  obtain ⟨C, hC⟩ := h n z₀.1 hz₀.1
  refine ⟨C * ‖(c51_π : (P × P) × (ℝ × ℝ) →L[ℝ] P × (ℝ × ℝ))‖ ^ n,
    (continuous_fst.tendsto z₀).eventually hC |>.mono fun z hz x => ?_⟩
  have e : (fun z : (P × P) × (ℝ × ℝ) => G (z.1.1, z.2)) = G ∘ c51_π := rfl
  rw [e, c51_π.iteratedFDeriv_comp_right hG _ (le_inf_nat n)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hz x) (by positivity)

lemma norm_iteratedFDeriv_clm_le {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (x : X) :
    ∀ j : ℕ, 1 ≤ j → ‖iteratedFDeriv ℝ j L x‖ ≤ ‖L‖
  | 0, h => absurd h (by norm_num)
  | j + 1, _ => by
    rw [← norm_iteratedFDeriv_fderiv]
    have e : _root_.fderiv ℝ L = fun _ => L := funext fun y => L.fderiv
    rw [e]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [iteratedFDeriv_const_of_ne hj.ne']; simp

/-- `((p, q), x) ↦ F(p, x)(q, 0)` for a family of linear maps `F` in the class. -/
lemma c51_Bdd.applyι {B : Set P} {F : P × (ℝ × ℝ) → (P × (ℝ × ℝ)) →L[ℝ] E}
    (hFc : ContDiff ℝ ∞ F) (h : c51_Bdd B F) :
    c51_Bdd (B ×ˢ (univ : Set P)) (fun z : (P × P) × (ℝ × ℝ) => F (z.1.1, z.2) (c51_ι z)) := by
  have hF := h.lift hFc
  have hFs : ContDiff ℝ ∞ fun z : (P × P) × (ℝ × ℝ) => F (z.1.1, z.2) :=
    rp255_contDiff_base hFc
  intro n z₀ hz₀
  obtain ⟨C, hC⟩ := hF.upTo n hz₀
  set K : ℝ := max (‖z₀.2‖ + 1) ‖(c51_ι : (P × P) × (ℝ × ℝ) →L[ℝ] P × (ℝ × ℝ))‖
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * K, ?_⟩
  have hq : ∀ᶠ z : P × P in 𝓝 z₀, ‖z.2‖ ≤ ‖z₀.2‖ + 1 :=
    (continuous_snd.norm.continuousAt (x := z₀)).eventually (eventually_le_nhds (lt_add_one _))
  filter_upwards [hC, hq] with z hz hzq x
  refine (norm_iteratedFDeriv_clm_apply hFs (c51_ι (P := P)).contDiff (z, x) (le_inf_nat n)).trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have a1 := hz x i hi'
  have c1 : 0 ≤ C := (norm_nonneg _).trans a1
  have a2 : ‖iteratedFDeriv ℝ (n - i) (c51_ι : (P × P) × (ℝ × ℝ) →L[ℝ] P × (ℝ × ℝ)) (z, x)‖ ≤
      K := by
    rcases Nat.eq_zero_or_pos (n - i) with h0 | h1
    · rw [h0, norm_iteratedFDeriv_zero, c51_ι_apply, Prod.norm_def]
      simp only [norm_zero]
      refine le_max_of_le_left ?_
      rw [max_eq_left (norm_nonneg _)]
      exact hzq
    · exact (norm_iteratedFDeriv_clm_le _ _ _ h1).trans (le_max_right _ _)
  have : 0 ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
  gcongr

/-- **The derivative in the parameter**: `((p, q), x) ↦ ∂_p G(p, x) q = DG(p, x)(q, 0)`. -/
lemma c51_Bdd.dirP {B : Set P} {G : P × (ℝ × ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (h : c51_Bdd B G) :
    c51_Bdd (B ×ˢ (univ : Set P)) (fun z : (P × P) × (ℝ × ℝ) => rp255_dP G (z.1.1, z.2) z.1.2) := by
  have e : (fun z : (P × P) × (ℝ × ℝ) => rp255_dP G (z.1.1, z.2) z.1.2) =
      fun z => (_root_.fderiv ℝ G (z.1.1, z.2)) (c51_ι z) := by
    funext z; exact c51_fderiv_par hG z.1.1 z.1.2 z.2
  rw [e]
  exact h.fderiv.applyι (contDiff_fderiv_inf hG)

/-! ## 3. The chain-rule terms -/

/-- Smooth coefficients in the class. -/
def c51_PBdd (B : Set P) (L : List (PTerm P)) : Prop :=
  ∀ T ∈ L, ContDiff ℝ ∞ T.1 ∧ c51_Bdd B T.1

lemma c51_PBdd.pstep {B : Set P} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨB : c51_Bdd B (fun z => _root_.fderiv ℝ Ψ z)) (w : ℝ × ℝ) :
    ∀ {L : List (PTerm P)}, c51_PBdd B L → c51_PBdd B (rp255_pstep Ψ w L)
  | [], _ => fun T hT => by simp [rp255_pstep] at hT
  | T :: L, h => by
    obtain ⟨h1, h2⟩ := h T (List.mem_cons_self ..)
    have hL := c51_PBdd.pstep hΨ hΨB w (fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))
    have hΨw := rp255_contDiff_fderiv_snd_vec hΨ w
    intro T' hT'
    simp only [rp255_pstep, List.mem_cons] at hT'
    rcases hT' with rfl | rfl | rfl | hT'
    · exact ⟨rp255_contDiff_fderiv_snd h1 w, h2.dirX h1 w⟩
    · refine ⟨h1.mul (contDiff_fst.comp hΨw), ?_⟩
      exact h2.mul h1 (contDiff_fst.comp hΨw)
        (hΨB.dirX_vec hΨ w (ContinuousLinearMap.fst ℝ ℝ ℝ))
    · refine ⟨h1.mul (contDiff_snd.comp hΨw), ?_⟩
      exact h2.mul h1 (contDiff_snd.comp hΨw)
        (hΨB.dirX_vec hΨ w (ContinuousLinearMap.snd ℝ ℝ ℝ))
    · exact hL T' hT'

lemma c51_PBdd.iterate {B : Set P} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨB : c51_Bdd B (fun z => _root_.fderiv ℝ Ψ z)) (w : ℝ × ℝ) :
    ∀ (n : ℕ) {L : List (PTerm P)}, c51_PBdd B L → c51_PBdd B ((rp255_pstep Ψ w)^[n] L)
  | 0, _, h => h
  | n + 1, _, h => by
    rw [Function.iterate_succ_apply']; exact (c51_PBdd.iterate hΨ hΨB w n h).pstep hΨ hΨB w

theorem c51_PBdd.pterms {B : Set P} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨB : c51_Bdd B (fun z => _root_.fderiv ℝ Ψ z)) {L : List (PTerm P)} (h : c51_PBdd B L)
    (i j : ℕ) : c51_PBdd B (rp255_pterms Ψ L i j) :=
  c51_PBdd.iterate hΨ hΨB _ i (c51_PBdd.iterate hΨ hΨB _ j h)

lemma c51_PBdd.pL0 {B : Set P} {b : P × (ℝ × ℝ) → ℝ} (hb : ContDiff ℝ ∞ b) (hbB : c51_Bdd B b) :
    c51_PBdd B (rp255_pL0 b) := by
  intro T hT
  simp only [rp255_pL0, List.mem_singleton] at hT
  subst hT; exact ⟨hb, hbB⟩

/-- **A uniform bound of finitely many coefficients** near `p₀`. -/
lemma c51_PBdd.exists_bound {B : Set P} {p₀ : P} (hp₀ : p₀ ∈ B) :
    ∀ {L : List (PTerm P)}, c51_PBdd B L →
      ∃ C, 0 ≤ C ∧ ∀ᶠ p in 𝓝 p₀, ∀ T ∈ L, ∀ x, |T.1 (p, x)| ≤ C
  | [], _ => ⟨0, le_rfl, Eventually.of_forall fun p T hT => by simp at hT⟩
  | T :: L, h => by
    obtain ⟨C₀, hC₀, hL⟩ := c51_PBdd.exists_bound hp₀
      (fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))
    obtain ⟨C₁, hC₁⟩ := (h T (List.mem_cons_self ..)).2.bound0 hp₀
    refine ⟨max C₀ C₁, le_max_of_le_left hC₀, (hL.and hC₁).mono fun p hp T' hT' x => ?_⟩
    rcases List.mem_cons.1 hT' with rfl | hT'
    · have := hp.2 x; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right _ _)
    · exact (hp.1 T' hT' x).trans (le_max_left _ _)

/-! ## 4. The coefficients of the derivative family -/

lemma c51_rp255_dΨ_eq {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (z : (P × P) × (ℝ × ℝ)) : rp255_dΨ Ψ z = _root_.fderiv ℝ Ψ (z.1.1, z.2) (c51_ι z) :=
  c51_fderiv_par hΨ z.1.1 z.1.2 z.2

lemma c51_Bdd.dΨ {B : Set P} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨB : c51_Bdd B (fun z => _root_.fderiv ℝ Ψ z)) (L : ℝ × ℝ →L[ℝ] ℝ) :
    c51_Bdd (B ×ˢ (univ : Set P)) (fun z => L (rp255_dΨ Ψ z)) := by
  have e : (fun z => L (rp255_dΨ Ψ z)) = fun z : (P × P) × (ℝ × ℝ) =>
      L (_root_.fderiv ℝ Ψ (z.1.1, z.2) (c51_ι z)) := by
    funext z; rw [c51_rp255_dΨ_eq hΨ]
  rw [e]
  have hc : ContDiff ℝ ∞ fun z : (P × P) × (ℝ × ℝ) =>
      _root_.fderiv ℝ Ψ (z.1.1, z.2) (c51_ι z) :=
    (rp255_contDiff_base (contDiff_fderiv_inf hΨ)).clm_apply (c51_ι (P := P)).contDiff
  exact (hΨB.applyι (contDiff_fderiv_inf hΨ)).clm_comp hc L

end GWMemoir.Comp51
