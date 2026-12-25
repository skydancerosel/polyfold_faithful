import SFT.Fredholm.CoefficientLimit
import SFT.Fredholm.SmoothInverses
import SFT.Fredholm.UniformDerivative

/-!
# The estimate for the filled section on a surface with necks, from the core and the necks

Preparation for the filled section near a building (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 3.1.11 and
Theorem 3.7.1; for nodes, *Applications of Polyfold Theory I*, §4.3).  The estimate `Contracts` for a family of maps `f_p(c, x)`, `c` in a space `C` of finite dimension, is put together from estimates on the core and on the necks.

* `Necks.Cuts`: the cut-off operators `χ` of the core and `c'_n` of the necks, `χ y + ∑_n η'_n c'_n ρ'_n y = y`, and how they fit to the families `L_n`.
* `NeckForm`: on the neck `n` the map `f` is `g_n(p, r_n c + ρ_n x)` where `c'_n ≠ 0`, and `g_n` has the estimate with the family `(K_n, L_n)`.
* **`Necks.contracts`**: then `f` has the estimate with the family `(c, x) ↦ K_p c + (T_p + Z) x`, `T_p = Necks.op`, on this level.
* **`Necks.exists_constants`**: if this holds on every level, there is one sc-operator `k` with the estimate for `(c, x) ↦ k c + (T_p + Z) x` on every level.
* `isConstFamily_constZ`: this is a family as in `IsConstFamily`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Topology Filter Set Function Polyfold
open GWMemoir GWMemoir.General
open GWMemoir.Neck (isScDomain_famDom)

noncomputable section

namespace SFT.Fredholm

variable {P : Type*} [TopologicalSpace P] {p₀ : P}

/-! ## 1. General rules -/

section Rules

variable {V W V' W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- Maps which are equal near `(p₀, 0)`. -/
theorem Contracts.congr_near {f g : P → V → W} {T : P → V →L[ℝ] W} (h : Contracts g T p₀) (e : ∃ r > 0, ∀ᶠ p in 𝓝 p₀, ∀ k : V, ‖k‖ < r → f p k = g p k) : Contracts f T p₀ := fun ε hε => by
  obtain ⟨r, hr, h1⟩ := h ε hε
  obtain ⟨r', hr', h2⟩ := e
  refine ⟨min r r', lt_min hr hr', ?_⟩
  filter_upwards [h1, h2] with p a1 a2 k k' hk hk'
  rw [a2 k (hk.trans_le (min_le_right _ _)), a2 k' (hk'.trans_le (min_le_right _ _))]
  exact a1 k k' (hk.trans_le (min_le_left _ _)) (hk'.trans_le (min_le_left _ _))

/-- **A map which does not depend on `p`** has the estimate with a fixed operator if and only if it is strictly differentiable at `0`. -/
theorem contracts_const_iff {f : V → W} {T : V →L[ℝ] W} : Contracts (fun _ : P => f) (fun _ => T) p₀ ↔ HasStrictFDerivAt f T 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨r, hr, h1⟩ := h ε hε
    have h2 := h1.self_of_nhds
    filter_upwards [Metric.ball_mem_nhds (0 : V × V) hr] with x hx
    have hx' : ‖x‖ < r := mem_ball_zero_iff.1 hx
    exact h2 x.1 x.2 ((norm_fst_le x).trans_lt hx') ((norm_snd_le x).trans_lt hx')
  · intro h ε hε
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 (h hε)
    refine ⟨r, hr, Eventually.of_forall fun p k k' hk hk' => h1 (y := (k, k')) ?_⟩
    rw [show ((0 : V), (0 : V)) = 0 from rfl, dist_zero_right, Prod.norm_def]
    exact max_lt hk hk'

/-- Two operators for one map are equal. -/
theorem contracts_unique {f : P → V → W} {T S : P → V →L[ℝ] W} (h : Contracts f T p₀) (h' : Contracts f S p₀) : T p₀ = S p₀ :=
  (contracts_const_iff.1 h.at_self).hasFDerivAt.unique (contracts_const_iff.1 h'.at_self).hasFDerivAt

/-- **Patching with a partition of the identity** of the target. -/
theorem contracts_of_partition {𝒜 : Type*} [Fintype 𝒜] {f : P → V → W} {T : P → V →L[ℝ] W} (A : 𝒜 → W →L[ℝ] W) (hA : ∀ y, ∑ a, A a y = y) (h : ∀ a, Contracts (fun p x => A a (f p x)) (fun p => (A a).comp (T p)) p₀) :
    Contracts f T p₀ := by
  have h1 := Contracts.sum Finset.univ (fun a _ => h a)
  have e : (fun p => ∑ a, (A a).comp (T p)) = T := funext fun p => ContinuousLinearMap.ext fun x => by
    rw [_root_.sum_apply]; exact hA (T p x)
  rw [e] at h1
  simpa only [hA] using h1

end Rules

/-! ## 2. The core and the necks, on one level -/

section Patching

variable {E F : ScBanach} {𝒩 : Type*} [Fintype 𝒩]

/-- **The cut-off operators** `χ` of the core and `c'_n` of the necks, on the level `m`. -/
structure Necks.Cuts (H : Necks P E F 𝒩) (p₀ : P) (m : ℕ) where
  χ : F m →L[ℝ] F m
  c' : ∀ n, H.Y n m →L[ℝ] H.Y n m
  sum : ∀ y, χ y + ∑ n, H.η' n m (c' n (H.ρ' n m y)) = y
  /-- Where `c'_n ≠ 0`, the restriction and the extension are inverse to each other. -/
  res : ∀ n y, c' n (H.ρ' n m (H.η' n m y)) = c' n y
  /-- Off the inner part of the neck the change of the operators is small. -/
  small : ∀ n, Tendsto (fun p => ‖(χ.comp (H.η' n m)).comp (H.dif p₀ n m p)‖) (𝓝 p₀) (𝓝 0)

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- **The form of the maps `f_p(c, x)` on the neck `n`**: where the cut-off operator `c'` is not `0`, the map is `g_p(r c + (0, ρ_n x))`, `(c, x)` near `0`; `g_p(c', x')` has the estimate with the family `(K_p, L_n(p) + Z')`.
The space `C'` contains the parameters of the neck which occur in coefficients only, `r` the reading of the constants on the neck, and `Z'` is an operator of order zero. -/
structure NeckForm (H : Necks P E F 𝒩) (p₀ : P) (m : ℕ) (n : 𝒩) (c' : H.Y n m →L[ℝ] H.Y n m) (f : P → C × E m → F m) (C' : Type*) [NormedAddCommGroup C'] [NormedSpace ℝ C'] where
  g : P → C' × H.X n m → H.Y n m
  K : P → C' →L[ℝ] H.Y n m
  Z' : H.X n m →L[ℝ] H.Y n m
  r : C →L[ℝ] C' × H.X n m
  eq : ∃ ε > 0, ∀ᶠ p in 𝓝 p₀, ∀ x : C × E m, ‖x‖ < ε → c' (H.ρ' n m (f p x)) = c' (g p (r x.1 + (0, H.ρ n m x.2)))
  contracts : Contracts g (fun p => (K p).coprod (H.L n p m + Z')) p₀
  strong_K : StrongAt K p₀
  strong_L : StrongAt (fun p => H.L n p m) p₀

variable {H : Necks P E F 𝒩} {D : ScOperator E F} {m : ℕ}

/-- **The estimate on the whole surface**, on one level: `D + Z` is the derivative of `x ↦ f(0, x)` without gluing; on the core `χ f_p(c, x)` has the estimate with a family `(c, x) ↦ K_p c + A₀ x`, and on every neck `f` has the form `NeckForm`.  Then `f` has the estimate with the family
`(c, x) ↦ K_p c + (T_p + Z) x`, `T_p = D + ∑_n η'_n (L_n(p) - L_n(p₀)) ρ_n`, where `K` is strongly continuous. -/
theorem Necks.contracts (Q : H.Cuts p₀ m) {Z : E m →L[ℝ] F m} {f : P → C × E m → F m} (hD : HasFDerivAt (fun x => f p₀ (0, x)) (D m + Z) 0) {K₀ : P → C →L[ℝ] F m} (hK₀ : StrongAt K₀ p₀)
    {A₀ : E m →L[ℝ] F m} (hcore : Contracts (fun p x => Q.χ (f p x)) (fun p => (K₀ p).coprod A₀) p₀) {C' : 𝒩 → Type*} [∀ n, NormedAddCommGroup (C' n)] [∀ n, NormedSpace ℝ (C' n)] (N : ∀ n, NeckForm H p₀ m n (Q.c' n) f (C' n)) :
    ∃ K : P → C →L[ℝ] F m, StrongAt K p₀ ∧ Contracts f (fun p => (K p).coprod (H.op D p₀ p m + Z)) p₀ := by
  have hin : HasFDerivAt (fun x : E m => ((0 : C), x)) (ContinuousLinearMap.inr ℝ C (E m)) 0 := (ContinuousLinearMap.inr ℝ C (E m)).hasFDerivAt
  obtain rfl : A₀ = Q.χ.comp (D m + Z) := by
    have a1 : HasFDerivAt (fun x => Q.χ (f p₀ x)) ((K₀ p₀).coprod A₀) ((0 : C), (0 : E m)) := (contracts_const_iff.1 hcore.at_self).hasFDerivAt
    have a2 := (a1.comp (0 : E m) hin).unique (Q.χ.hasFDerivAt.comp (0 : E m) hD)
    rw [← a2]; exact ContinuousLinearMap.ext fun x => by simp
  have hread : ∀ n x, Q.c' n (H.ρ' n m (D m x + Z x)) = Q.c' n ((H.L n p₀ m + (N n).Z') (H.ρ n m x)) := fun n x => by
    obtain ⟨ε, hε, h⟩ := (N n).eq
    have a1 : HasFDerivAt ((N n).g p₀) (((N n).K p₀).coprod (H.L n p₀ m + (N n).Z')) ((0 : C' n), H.ρ n m 0) := by
      rw [map_zero]; exact (contracts_const_iff.1 (N n).contracts.at_self).hasFDerivAt
    have a2 : HasFDerivAt (fun x : E m => ((0 : C' n), H.ρ n m x)) ((ContinuousLinearMap.inr ℝ (C' n) (H.X n m)).comp (H.ρ n m)) 0 := ((ContinuousLinearMap.inr ℝ (C' n) (H.X n m)).comp (H.ρ n m)).hasFDerivAt
    have a3 := (Q.c' n).hasFDerivAt.comp (0 : E m) (a1.comp (0 : E m) a2)
    have a4 := ((Q.c' n).comp (H.ρ' n m)).hasFDerivAt.comp (0 : E m) hD
    have a5 : ((Q.c' n).comp (H.ρ' n m)) ∘ (fun x => f p₀ (0, x)) =ᶠ[𝓝 0] (Q.c' n) ∘ (N n).g p₀ ∘ fun x : E m => ((0 : C' n), H.ρ n m x) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E m) hε] with y hy
      have := h.self_of_nhds ((0 : C), y) (by rw [Prod.norm_def, norm_zero]; exact max_lt hε (mem_ball_zero_iff.1 hy))
      rw [map_zero, zero_add] at this
      exact this
    have a6 := congrArg (fun T : E m →L[ℝ] H.Y n m => T x) (a4.unique (a3.congr_of_eventuallyEq a5))
    simpa using a6
  let G : ∀ n, P → C' n × H.X n m →L[ℝ] H.Y n m := fun n p => ((N n).K p).coprod (H.L n p m + (N n).Z')
  let R : ∀ n, C × E m →L[ℝ] C' n × H.X n m := fun n => ((N n).r).coprod ((ContinuousLinearMap.inr ℝ (C' n) (H.X n m)).comp (H.ρ n m))
  let B : ∀ n, H.Y n m →L[ℝ] F m := fun n => (H.η' n m).comp (Q.c' n)
  have hG : ∀ n, StrongAt (G n) p₀ := fun n => by
    have h1 := ((N n).strong_K.comp (StrongAt.const (ContinuousLinearMap.fst ℝ (C' n) (H.X n m)))).add (((N n).strong_L.add (StrongAt.const (N n).Z')).comp (StrongAt.const (ContinuousLinearMap.snd ℝ (C' n) (H.X n m))))
    exact h1
  have h1 : ∀ n, Contracts (fun p x => H.η' n m (Q.c' n (H.ρ' n m (f p x)))) (fun p => (B n).comp ((G n p).comp (R n))) p₀ := fun n => by
    refine ((N n).contracts.comp (B n) (R n)).congr_near ?_
    obtain ⟨ε, hε, h⟩ := (N n).eq
    exact ⟨ε, hε, h.mono fun p hp x hx => congrArg (H.η' n m) (hp x hx)⟩
  have h2 := hcore.add (Contracts.sum Finset.univ fun n _ => h1 n)
  simp only [Q.sum] at h2
  refine ⟨fun p => K₀ p + ∑ n, (B n).comp ((G n p).comp (N n).r), ?_, h2.perturb ?_⟩
  · have h3 : ∀ s : Finset 𝒩, StrongAt (fun p => ∑ n ∈ s, (B n).comp ((G n p).comp (N n).r)) p₀ := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using StrongAt.const (p₀ := p₀) (0 : C →L[ℝ] F m)
      | insert n s hn ih => simpa only [Finset.sum_insert hn] using ((StrongAt.const (B n)).comp ((hG n).comp (StrongAt.const (N n).r))).add ih
    exact hK₀.add (h3 _)
  · have h3 : Tendsto (fun p => ∑ n, ‖(Q.χ.comp (H.η' n m)).comp (H.dif p₀ n m p)‖ * ‖H.ρ n m‖) (𝓝 p₀) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun n _ => (Q.small n).mul_const ‖H.ρ n m‖
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => by positivity) fun x => ?_) h3
    have e1 : ∀ n, Q.c' n (H.ρ' n m (H.op D p₀ p m x.2 + Z x.2)) = Q.c' n ((H.L n p m + (N n).Z') (H.ρ n m x.2)) := fun n => by
      have e2 : H.ρ' n m (∑ k, H.η' k m (H.dif p₀ k m p (H.ρ k m x.2))) = H.ρ' n m (H.η' n m (H.dif p₀ n m p (H.ρ n m x.2))) := by
        rw [map_sum]; exact Finset.sum_eq_single n (fun k _ hk => H.disj' n k hk.symm m _) fun h => absurd (Finset.mem_univ n) h
      rw [Necks.op_apply, add_right_comm, map_add, map_add, hread, e2, Q.res]
      simp only [Necks.dif, _root_.add_apply, _root_.sub_apply, map_sub, map_add]; abel
    have e3 : Q.χ (H.op D p₀ p m x.2 + Z x.2) = Q.χ (D m x.2 + Z x.2) + ∑ n, Q.χ (H.η' n m (H.dif p₀ n m p (H.ρ n m x.2))) := by
      rw [Necks.op_apply, map_add, map_add, map_add, map_sum]; abel
    have e4 := Q.sum (H.op D p₀ p m x.2 + Z x.2)
    simp only [e1, e3] at e4
    have e5 : (((K₀ p + ∑ n, (B n).comp ((G n p).comp (N n).r)).coprod (H.op D p₀ p m + Z)) - ((K₀ p).coprod (Q.χ.comp (D m + Z)) + ∑ n, (B n).comp ((G n p).comp (R n)))) x =
        ∑ n, Q.χ (H.η' n m (H.dif p₀ n m p (H.ρ n m x.2))) := by
      have e6 : ∀ n, (B n).comp ((G n p).comp (R n)) x = (B n).comp ((G n p).comp (N n).r) x.1 + H.η' n m (Q.c' n ((H.L n p m + (N n).Z') (H.ρ n m x.2))) := fun n => by
        have e7 : R n x = (N n).r x.1 + (0, H.ρ n m x.2) := rfl
        have e8 : G n p (0, H.ρ n m x.2) = (H.L n p m + (N n).Z') (H.ρ n m x.2) := by simp [G]
        change B n (G n p (R n x)) = B n (G n p ((N n).r x.1)) + _
        rw [e7, map_add, map_add, e8]; rfl
      rw [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coprod_apply, _root_.add_apply, _root_.sum_apply, _root_.sum_apply, _root_.add_apply, ← e4]
      simp only [e6, Finset.sum_add_distrib, ContinuousLinearMap.comp_apply, _root_.add_apply]; abel
    rw [e5, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    refine (((Q.χ.comp (H.η' n m)).comp (H.dif p₀ n m p)).le_opNorm (H.ρ n m x.2)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (((H.ρ n m).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _))) (norm_nonneg _)

/-- **Another space of parameters.** -/
def Necks.comap {P' : Type*} (H : Necks P E F 𝒩) (θ : P' → P) : Necks P' E F 𝒩 := { H with L := fun n p => H.L n (θ p) }

lemma Necks.op_comap {P' : Type*} [TopologicalSpace P'] (H : Necks P E F 𝒩) (θ : P' → P) (D : ScOperator E F) (q₀ q : P') : (H.comap θ).op D q₀ q = H.op D (θ q₀) (θ q) := rfl

/-- **Example**: `f_p(c, x) = k c + ∑_n η'_n L_n(p) ρ_n x`, with `D = ∑_n η'_n L_n(p₀) ρ_n`, has the form which is asked for on the core and on every neck. -/
theorem Necks.contracts_example (Q : H.Cuts p₀ m) (hL : ∀ n, StrongAt (fun p => H.L n p m) p₀) (k : C →L[ℝ] F m) :
    ∃ f : P → C × E m → F m, (∀ p x, f p x = k x.1 + ∑ n, H.η' n m (H.L n p m (H.ρ n m x.2))) ∧ HasFDerivAt (fun x => f p₀ (0, x)) (∑ n, (H.η' n m).comp ((H.L n p₀ m).comp (H.ρ n m))) 0 ∧
      Contracts (fun p x => Q.χ (f p x)) (fun _ => (Q.χ.comp k).coprod (Q.χ.comp (∑ n, (H.η' n m).comp ((H.L n p₀ m).comp (H.ρ n m))))) p₀ ∧ ∀ n, Nonempty (NeckForm H p₀ m n (Q.c' n) f C) := by
  refine ⟨fun p x => k x.1 + ∑ n, H.η' n m (H.L n p m (H.ρ n m x.2)), fun _ _ => rfl, ?_, ?_, fun n => ⟨⟨fun p x => H.ρ' n m (k x.1) + H.L n p m x.2, fun _ => (H.ρ' n m).comp k, 0, ContinuousLinearMap.inl ℝ C _, ⟨1, one_pos, ?_⟩, ?_, StrongAt.const _, hL n⟩⟩⟩
  · have e : (fun x : E m => k (0 : C) + ∑ n, H.η' n m (H.L n p₀ m (H.ρ n m x))) = fun x => (∑ n, (H.η' n m).comp ((H.L n p₀ m).comp (H.ρ n m))) x := funext fun x => by simp
    exact e ▸ ContinuousLinearMap.hasFDerivAt _
  · have h1 : Contracts (fun p (x : C × E m) => Q.χ (k x.1 + ∑ n, H.η' n m (H.L n p m (H.ρ n m x.2)))) (fun p => (Q.χ.comp k).coprod (Q.χ.comp (∑ n, (H.η' n m).comp ((H.L n p m).comp (H.ρ n m))))) p₀ := fun ε hε =>
      ⟨1, one_pos, Eventually.of_forall fun p x x' _ _ => by
        refine le_of_eq_of_le (norm_eq_zero.2 ?_) (by positivity)
        simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply, map_sub, map_add]; abel⟩
    refine h1.perturb ?_
    have h3 : Tendsto (fun p => ∑ n, ‖(Q.χ.comp (H.η' n m)).comp (H.dif p₀ n m p)‖ * ‖H.ρ n m‖) (𝓝 p₀) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun n _ => (Q.small n).mul_const ‖H.ρ n m‖
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => by positivity) fun x => ?_) h3
    have e : ((Q.χ.comp k).coprod (Q.χ.comp (∑ n, (H.η' n m).comp ((H.L n p₀ m).comp (H.ρ n m)))) - (Q.χ.comp k).coprod (Q.χ.comp (∑ n, (H.η' n m).comp ((H.L n p m).comp (H.ρ n m))))) x =
        -∑ n, Q.χ (H.η' n m (H.dif p₀ n m p (H.ρ n m x.2))) := by
      simp only [_root_.sub_apply, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply, map_sum, Necks.dif, map_sub, Finset.sum_sub_distrib]; abel
    rw [e, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    refine (((Q.χ.comp (H.η' n m)).comp (H.dif p₀ n m p)).le_opNorm (H.ρ n m x.2)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (((H.ρ n m).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _))) (norm_nonneg _)
  · refine Eventually.of_forall fun p x _ => ?_
    have e2 : H.ρ' n m (∑ l, H.η' l m (H.L l p m (H.ρ l m x.2))) = H.ρ' n m (H.η' n m (H.L n p m (H.ρ n m x.2))) := by
      rw [map_sum]; exact Finset.sum_eq_single n (fun l _ hl => H.disj' n l hl.symm m _) fun h => absurd (Finset.mem_univ n) h
    rw [map_add, e2, map_add, Q.res]; simp
  · exact fun ε hε => ⟨1, one_pos, Eventually.of_forall fun p x x' _ _ => by
      refine le_of_eq_of_le (norm_eq_zero.2 ?_) (by positivity)
      simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, map_sub, add_zero]; abel⟩

end Patching

/-! ## 3. All levels -/

section Levels

variable {E F : ScBanach} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

/-- **The operators on the constants may be taken at `p₀`, and they form one sc-operator.**  The maps `f^m_p(c, x)` on the levels fit together at `p₀`, for `x = 0` and small `c`. -/
theorem exists_constants {f : ∀ m, P → C × E m → F m} (hf : ∀ m, ∃ ε > 0, ∀ c : C, ‖c‖ < ε → F.incl m (f (m + 1) p₀ (c, 0)) = f m p₀ (c, 0)) {A : ∀ m, P → E m →L[ℝ] F m}
    (h : ∀ m, ∃ K : P → C →L[ℝ] F m, StrongAt K p₀ ∧ Contracts (f m) (fun p => (K p).coprod (A m p)) p₀) :
    ∃ k : ScOperator (ScBanach.const C) F, ∀ m, Contracts (f m) (fun p => (show C →L[ℝ] F m from k m).coprod (A m p)) p₀ := by
  choose K hK hc using h
  have h1 : ∀ m, Contracts (fun p c => f m p (c, 0)) (fun p => K m p) p₀ := fun m => by
    have := (hc m).comp (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.inl ℝ C (E m))
    refine (this.perturb (T' := fun p => K m p) ?_)
    refine tendsto_const_nhds.congr fun p => ?_
    rw [eq_comm, norm_eq_zero, sub_eq_zero]
    exact ContinuousLinearMap.ext fun c => by simp
  have h2 : ∀ m c, F.incl m (K (m + 1) p₀ c) = K m p₀ c := fun m c => by
    have a1 := ((h1 (m + 1)).comp (F.incl m) (ContinuousLinearMap.id ℝ C)).at_self
    have a2 : Contracts (fun (_ : P) c => F.incl m (f (m + 1) p₀ (c, 0))) (fun _ => K m p₀) p₀ := by
      obtain ⟨ε, hε, h3⟩ := hf m
      exact (h1 m).at_self.congr_near ⟨ε, hε, Eventually.of_forall fun _ => h3⟩
    exact congrArg (fun T : C →L[ℝ] F m => T c) (contracts_unique a1 a2)
  refine ⟨⟨fun m => K m p₀, fun m c => h2 m c⟩, fun m => (hc m).perturb ?_⟩
  have h3 : Tendsto (fun p => ‖K m p - K m p₀‖) (𝓝 p₀) (𝓝 0) := tendsto_norm_of_finite fun c =>
    ContinuousAt.tendsto (ContinuousAt.comp (f := fun p : P => (p, c)) (hK m c) (continuous_id.prodMk continuous_const).continuousAt)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_) h3
  have e : ((show C →L[ℝ] F m from K m p₀).coprod (A m p) - (K m p).coprod (A m p)) x = -((K m p - K m p₀) x.1) := by
    simp only [_root_.sub_apply, ContinuousLinearMap.coprod_apply]; abel
  refine (congrArg norm e).trans_le ?_
  rw [norm_neg]
  exact ((K m p - K m p₀).le_opNorm x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg _))

end Levels

section Family

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {E F : ScBanach}

/-- The operators `(c, x) ↦ T x + Z x + k c`. -/
def constZ (T : ScOperator E F) (Z : ScPlus E F) (k : ScOperator (ScBanach.const K) F) : ScOperator ((ScBanach.const K).prod E) F := (((T.add Z.toScOperator).comp (sndSc K E)).add (k.comp (fstSc K E)))

lemma constZ_eq (T : ScOperator E F) (Z : ScPlus E F) (k : ScOperator (ScBanach.const K) F) (m : ℕ) : constZ T Z k m = (show K →L[ℝ] F m from k m).coprod (T m + Z.toScOperator m) :=
  ContinuousLinearMap.ext fun x => add_comm (T m x.2 + Z.toScOperator m x.2) (k m x.1)

/-- **The family `S_b(c, x) = T_b x + Z x + k c`**, with a fixed operator `Z` of order zero and fixed constants. -/
theorem isConstFamily_constZ {Ct : Set G} (hCt : IsPartialQuadrant (ScBanach.const G) Ct) {T : G → ScOperator E F} {O : Set G} (hO : IsOpen O) (hO0 : (0 : G) ∈ O)
    (hT : IsScSmooth (E := (ScBanach.const G).prod E) (F := F) {q | q.1 ∈ O} fun q => T q.1 0 q.2) (Z : ScPlus E F) (k : ScOperator (ScBanach.const K) F) : IsConstFamily Ct T fun b => constZ (T b) Z k := by
  refine ⟨O, hO, hO0, ?_, fun q _ => ⟨Z, fun _ => k, fun m c => tendsto_const_nhds, fun m c x => rfl, fun m => ⟨fun _ => 0, tendsto_const_nhds, Eventually.of_forall fun p c x => ?_⟩⟩⟩
  · have hd := (isRelOpenInQuadrant_param hCt hO ((ScBanach.const K).prod E)).isScDomain
    let a : ScOperator (ScBanach.paramProd G ((ScBanach.const K).prod E)) ((ScBanach.const G).prod E) :=
      ⟨fun m => (ContinuousLinearMap.fst ℝ G (K × E m)).prod ((ContinuousLinearMap.snd ℝ K (E m)).comp (ContinuousLinearMap.snd ℝ G (K × E m))), fun _ _ => rfl⟩
    let b : ScOperator (ScBanach.paramProd G ((ScBanach.const K).prod E)) ((ScBanach.const K).prod E) := ⟨fun m => ContinuousLinearMap.snd ℝ G (K × E m), fun _ _ => rfl⟩
    exact ((IsScSmooth.comp hd (isScDomain_famDom hO) hT (a.isScSmooth hd) fun q hq => hq.1.1).add hd ((((Z.toScOperator.comp (sndSc K E)).add (k.comp (fstSc K E))).comp b).isScSmooth hd)).congr hd fun q _ =>
      (add_assoc (T q.1 0 q.2.2) (Z.toScOperator 0 q.2.2) (k 0 q.2.1)).symm
  · rw [zero_mul]
    exact (norm_eq_zero.2 (sub_self (T p m x + Z.toScOperator m x + k m c))).le

end Family

end SFT.Fredholm
