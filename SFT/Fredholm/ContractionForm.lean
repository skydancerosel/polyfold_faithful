import SFT.Fredholm.GluedFamily

/-!
# The contraction form over the gluing parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.8, 4.23, 4.25; HWZ, *Polyfold and Fredholm Theory*, Definition 3.1.7, §3.7;
Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 11.3 (stated there without proof).

A section, filled and read in a chart, is a family of maps `f_p : E_m → F_m` on every level `m`; `p` are the gluing parameters and the other parameters of finite dimension.
On every level it satisfies near `p₀` an estimate

`f_p(k) - f_p(k') = T_p(k - k') + e`, `‖e‖_m ≤ ε ‖k - k'‖_m`,

where `T_p` need not be continuous in `p` in the operator norm.

* **`Contracts f T p₀`**: this estimate. **`Contracts.glue`**: it holds for the section of a surface with the operators `T_p` of `Necks.op`, if it holds for the section
  without gluing, with `D`, and on every neck.
* **`exists_projected_inverse`**: for a family `T_p` with uniform parametrices, `E = ker T_{p₀} ⊕ X`, `F = C ⊕ im T_{p₀}`: uniformly bounded operators
  `I_p : F_m → X_m` with `I_p T_p = 1` on `X_m`, `I_p = 0` on `C`, and `y - T_p I_p y ∈ C`. **`exists_lower_bound`**: `‖x‖_m ≤ B ‖T_p x + c‖_m` for `x ∈ X_m`, `c ∈ C`.
* **`contraction_form`**: for `f` as above, `x ↦ x - I_p f_p(a + x)` is on `X_m` a contraction with a constant as small as one wants, uniformly for `p` near `p₀` and
  small `a`, `x`: the form which is required of a basic germ, on every level.
* **`Necks.contraction_form`**: the same for the family of a surface, all necks at once.
* `contracts_example`: the estimate for a map which is strictly differentiable at `0`.

The neighbourhoods of `p₀` depend on the level `m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Topology Filter Set Function Polyfold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Fredholm

variable {P : Type*} [TopologicalSpace P] {p₀ : P}

/-! ## 1. The estimate for a family of maps -/

section Contracts

variable {V W V' W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- **The estimate for a family of maps with the linear family `T_p`**: `f_p(k) - f_p(k') = T_p(k - k') + e`, `‖e‖ ≤ ε ‖k - k'‖`, for `p` near `p₀` and small `k`, `k'`. -/
def Contracts (f : P → V → W) (T : P → V →L[ℝ] W) (p₀ : P) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ᶠ p in 𝓝 p₀, ∀ k k' : V, ‖k‖ < r → ‖k'‖ < r → ‖f p k - f p k' - T p (k - k')‖ ≤ ε * ‖k - k'‖

namespace Contracts

variable {f g : P → V → W} {T S : P → V →L[ℝ] W}

theorem zero : Contracts (fun _ : P => fun _ : V => (0 : W)) (fun _ => 0) p₀ := fun ε hε =>
  ⟨1, one_pos, Eventually.of_forall fun p k k' _ _ => by simpa using by positivity⟩

theorem add (h : Contracts f T p₀) (h' : Contracts g S p₀) : Contracts (fun p k => f p k + g p k) (fun p => T p + S p) p₀ := by
  intro ε hε
  obtain ⟨r, hr, h1⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨r', hr', h2⟩ := h' (ε / 2) (half_pos hε)
  refine ⟨min r r', lt_min hr hr', ?_⟩
  filter_upwards [h1, h2] with p a1 a2 k k' hk hk'
  have b1 := a1 k k' (hk.trans_le (min_le_left _ _)) (hk'.trans_le (min_le_left _ _))
  have b2 := a2 k k' (hk.trans_le (min_le_right _ _)) (hk'.trans_le (min_le_right _ _))
  calc _ = ‖(f p k - f p k' - T p (k - k')) + (g p k - g p k' - S p (k - k'))‖ := by congr 1; simp only [_root_.add_apply]; abel
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq (by ring)))

theorem neg (h : Contracts f T p₀) : Contracts (fun p k => -f p k) (fun p => -T p) p₀ := by
  intro ε hε
  obtain ⟨r, hr, h1⟩ := h ε hε
  refine ⟨r, hr, h1.mono fun p a k k' hk hk' => ?_⟩
  calc _ = ‖-(f p k - f p k' - T p (k - k'))‖ := by congr 1; simp only [_root_.neg_apply]; abel
    _ ≤ _ := by rw [norm_neg]; exact a k k' hk hk'

theorem sum {𝒩 : Type*} (s : Finset 𝒩) {f : 𝒩 → P → V → W} {T : 𝒩 → P → V →L[ℝ] W} (h : ∀ n ∈ s, Contracts (f n) (T n) p₀) :
    Contracts (fun p k => ∑ n ∈ s, f n p k) (fun p => ∑ n ∈ s, T n p) p₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (h n (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- Composition with bounded linear maps. -/
theorem comp (h : Contracts f T p₀) (B : W →L[ℝ] W') (A : V' →L[ℝ] V) : Contracts (fun p k => B (f p (A k))) (fun p => B.comp ((T p).comp A)) p₀ := by
  intro ε hε
  set M := (‖B‖ + 1) * (‖A‖ + 1) with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨r, hr, h1⟩ := h (ε / M) (div_pos hε hM0)
  have hA : ∀ k : V', ‖k‖ < r / (‖A‖ + 1) → ‖A k‖ < r := fun k hk =>
    calc ‖A k‖ ≤ (‖A‖ + 1) * ‖k‖ := (A.le_opNorm k).trans (by gcongr; linarith)
      _ < r := by rwa [lt_div_iff₀' (by positivity)] at hk
  refine ⟨r / (‖A‖ + 1), by positivity, h1.mono fun p a k k' hk hk' => ?_⟩
  have b := a (A k) (A k') (hA k hk) (hA k' hk')
  calc _ = ‖B (f p (A k) - f p (A k') - T p (A k - A k'))‖ := by simp only [map_sub, ContinuousLinearMap.comp_apply]
    _ ≤ (‖B‖ + 1) * (ε / M * ((‖A‖ + 1) * ‖k - k'‖)) := by
        refine (B.le_opNorm _).trans (mul_le_mul (by linarith) (b.trans ?_) (norm_nonneg _) (by positivity))
        rw [← map_sub]
        exact mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans (by gcongr; linarith)) (by positivity)
    _ = _ := by rw [hM]; field_simp

theorem comap (h : Contracts f T p₀) {P' : Type*} [TopologicalSpace P'] {g : P' → P} {q₀ : P'} (hg : Tendsto g (𝓝 q₀) (𝓝 p₀)) :
    Contracts (fun q => f (g q)) (fun q => T (g q)) q₀ := fun ε hε => by
  obtain ⟨r, hr, h1⟩ := h ε hε
  exact ⟨r, hr, hg.eventually h1⟩

/-- The estimate at the parameter `p₀` alone. -/
theorem at_self (h : Contracts f T p₀) : Contracts (fun _ : P => f p₀) (fun _ => T p₀) p₀ := fun ε hε => by
  obtain ⟨r, hr, h1⟩ := h ε hε
  exact ⟨r, hr, Eventually.of_forall fun _ => h1.self_of_nhds⟩

end Contracts

/-- **Example**: a map which is strictly differentiable at `0`. -/
theorem contracts_example {f : V → W} {T : V →L[ℝ] W} (h : HasStrictFDerivAt f T 0) : Contracts (fun _ : P => f) (fun _ => T) p₀ := by
  intro ε hε
  have h1 := (h.isLittleO.def hε)
  rw [Metric.eventually_nhds_iff] at h1
  obtain ⟨r, hr, h2⟩ := h1
  refine ⟨r, hr, Eventually.of_forall fun _ k k' hk hk' => h2 (y := (k, k')) ?_⟩
  rw [dist_eq_norm]; simpa [Prod.norm_def] using ⟨hk, hk'⟩

end Contracts

/-! ## 2. Uniform inverses onto a complement -/

section Linear

variable {E F : ScBanach} {T : P → ScOperator E F} {m : ℕ}

/-- **Uniform inverses modulo `C`**: with `E = ker T_{p₀} ⊕ X`, `F = C ⊕ im T_{p₀}`, uniformly bounded operators `I_p : F_m → X_m` with `I_p T_p = 1` on `X_m`,
`I_p = 0` on `C`, and `y - T_p I_p y ∈ C`. -/
theorem exists_projected_inverse (s : ScFredholmSplitting (T p₀)) (L : LeftParametrixAt T p₀ m) (R : RightParametrixAt T p₀ m)
    (hT : StronglyContAt (fun p => T p m) p₀) :
    ∃ B, 0 < B ∧ ∃ I : P → F m →L[ℝ] E m, ∀ᶠ p in 𝓝 p₀, ‖I p‖ ≤ B ∧ (∀ y, I p y ∈ E.levelSub s.X m) ∧ (∀ x ∈ E.levelSub s.X m, I p (T p m x) = x) ∧
      (∀ c ∈ F.levelSub s.C m, I p c = 0) ∧ ∀ y, y - T p m (I p y) ∈ F.levelSub s.C m := by
  classical
  obtain ⟨B, hB, h⟩ := exists_uniform_inverse s L R hT
  refine ⟨B, hB, fun p => if hp : ∃ e : (E.levelSub s.X m × F.levelSub s.C m) ≃L[ℝ] F m,
      (∀ q, e q = T p m q.1 + q.2) ∧ ‖e.toContinuousLinearMap‖ ≤ B ∧ ‖e.symm.toContinuousLinearMap‖ ≤ B then
    (E.levelSub s.X m).subtypeL.comp ((ContinuousLinearMap.fst ℝ _ _).comp hp.choose.symm.toContinuousLinearMap) else 0, ?_⟩
  filter_upwards [h] with p hp
  rw [dif_pos hp]
  obtain ⟨h1, -, h3⟩ := hp.choose_spec
  set e := hp.choose
  have hs : ∀ (x : E.levelSub s.X m) (c : F.levelSub s.C m), e.symm (T p m x + c) = (x, c) := fun x c => by
    rw [ContinuousLinearEquiv.symm_apply_eq, h1]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ hB.le fun y => ?_, fun y => (e.symm y).1.2, fun x hx => ?_, fun c hc => ?_, fun y => ?_⟩
  · have a1 : ‖((e.symm y).1 : E m)‖ ≤ ‖e.symm y‖ := norm_fst_le (e.symm y)
    exact a1.trans ((e.symm.toContinuousLinearMap.le_opNorm y).trans (by gcongr))
  · have a1 := hs ⟨x, hx⟩ 0
    rw [ZeroMemClass.coe_zero, add_zero] at a1
    exact congrArg (fun q => ((q.1 : E.levelSub s.X m) : E m)) a1
  · have a1 := hs 0 ⟨c, hc⟩
    rw [ZeroMemClass.coe_zero, map_zero, zero_add] at a1
    exact congrArg (fun q => ((q.1 : E.levelSub s.X m) : E m)) a1
  · have a1 := h1 (e.symm y)
    rw [e.apply_symm_apply] at a1
    have a2 : y - T p m ((e.symm y).1 : E m) = (e.symm y).2 := sub_eq_iff_eq_add'.2 a1
    exact a2 ▸ (e.symm y).2.2

/-- **The uniform lower bound**: `‖x‖_m ≤ B ‖T_p x + c‖_m` for `x ∈ X_m`, `c ∈ C` and `p` near `p₀`. -/
theorem exists_lower_bound (s : ScFredholmSplitting (T p₀)) (L : LeftParametrixAt T p₀ m) (R : RightParametrixAt T p₀ m)
    (hT : StronglyContAt (fun p => T p m) p₀) :
    ∃ B, 0 < B ∧ ∀ᶠ p in 𝓝 p₀, ∀ x ∈ E.levelSub s.X m, ∀ c ∈ F.levelSub s.C m, ‖x‖ ≤ B * ‖T p m x + c‖ := by
  obtain ⟨B, hB, I, h⟩ := exists_projected_inverse s L R hT
  refine ⟨B, hB, h.mono fun p hp x hx c hc => ?_⟩
  obtain ⟨h1, -, h3, h4, -⟩ := hp
  calc ‖x‖ = ‖I p (T p m x + c)‖ := by rw [map_add, h3 x hx, h4 c hc, add_zero]
    _ ≤ _ := ((I p).le_opNorm _).trans (by gcongr)

/-- **The contraction form**: with the operators `I_p` of `exists_projected_inverse` the maps `x ↦ x - I_p f_p(a + x)` are contractions on `X_m`, with every constant
`ε > 0`, uniformly for `p` near `p₀` and small `a`, `x`. -/
theorem contraction_form (s : ScFredholmSplitting (T p₀)) (L : LeftParametrixAt T p₀ m) (R : RightParametrixAt T p₀ m) (hT : StronglyContAt (fun p => T p m) p₀)
    {f : P → E m → F m} (hf : Contracts f (fun p => T p m) p₀) :
    ∃ B, 0 < B ∧ ∃ I : P → F m →L[ℝ] E m, (∀ᶠ p in 𝓝 p₀, ‖I p‖ ≤ B ∧ (∀ y, I p y ∈ E.levelSub s.X m) ∧ (∀ x ∈ E.levelSub s.X m, I p (T p m x) = x) ∧
        (∀ c ∈ F.levelSub s.C m, I p c = 0) ∧ ∀ y, y - T p m (I p y) ∈ F.levelSub s.C m) ∧
      ∀ ε > 0, ∃ r > 0, ∀ᶠ p in 𝓝 p₀, ∀ a : E m, ‖a‖ < r → ∀ x ∈ E.levelSub s.X m, ∀ x' ∈ E.levelSub s.X m, ‖x‖ < r → ‖x'‖ < r →
        ‖(x - I p (f p (a + x))) - (x' - I p (f p (a + x')))‖ ≤ ε * ‖x - x'‖ := by
  obtain ⟨B, hB, I, h⟩ := exists_projected_inverse s L R hT
  refine ⟨B, hB, I, h, fun ε hε => ?_⟩
  obtain ⟨r, hr, h1⟩ := hf (ε / B) (div_pos hε hB)
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [h, h1] with p hp hq a ha x hx x' hx' hxr hxr'
  obtain ⟨b1, -, b3, -, -⟩ := hp
  have small : ∀ z : E m, ‖z‖ < r / 2 → ‖a + z‖ < r := fun z hz => (norm_add_le _ _).trans_lt (by linarith)
  have b := hq (a + x) (a + x') (small x hxr) (small x' hxr')
  rw [add_sub_add_left_eq_sub] at b
  have e : (x - I p (f p (a + x))) - (x' - I p (f p (a + x'))) = -I p (f p (a + x) - f p (a + x') - T p m (x - x')) := by
    rw [map_sub, map_sub (I p) (f p (a + x)), b3 _ (sub_mem hx hx')]; abel
  rw [e, norm_neg]
  calc _ ≤ B * (ε / B * ‖x - x'‖) := ((I p).le_opNorm _).trans (mul_le_mul b1 b (norm_nonneg _) hB.le)
    _ = _ := by field_simp

end Linear

/-! ## 3. The sections over a surface, all necks at once -/

namespace Necks

variable {E F : ScBanach} {𝒩 : Type*} [Fintype 𝒩] {H : Necks P E F 𝒩} {D : ScOperator E F} {m : ℕ}

/-- **The section of the surface**: `g` is the section without gluing, `φ_n` the section on the neck `n`. -/
def sec (H : Necks P E F 𝒩) (p₀ : P) (m : ℕ) (g : E m → F m) (φ : ∀ n, P → H.X n m → H.Y n m) (p : P) (k : E m) : F m :=
  g k + ∑ n, H.η' n m (φ n p (H.ρ n m k) - φ n p₀ (H.ρ n m k))

/-- **The estimate for the section of the surface**, from those without gluing and on the necks. -/
theorem _root_.SFT.Fredholm.Contracts.glue {g : E m → F m} {φ : ∀ n, P → H.X n m → H.Y n m} (hg : Contracts (fun _ : P => g) (fun _ => D m) p₀)
    (hφ : ∀ n, Contracts (φ n) (fun p => H.L n p m) p₀) : Contracts (H.sec p₀ m g φ) (fun p => H.op D p₀ p m) p₀ := by
  have h1 := fun n => ((hφ n).add (hφ n).at_self.neg).comp (H.η' n m) (H.ρ n m)
  have h2 := hg.add (Contracts.sum Finset.univ fun n _ => h1 n)
  intro ε hε
  obtain ⟨r, hr, h3⟩ := h2 ε hε
  refine ⟨r, hr, h3.mono fun p hp k k' hk hk' => ?_⟩
  have := hp k k' hk hk'
  simpa only [sec, op_eq, dif, sub_eq_add_neg] using this

/-- **The contraction form of the section of a surface**, all necks at once, the parameters without gluing included: with `E = ker D ⊕ X`, `F = C ⊕ im D`, on every level
on which the data `Patch` are given. -/
theorem contraction_form (s : ScFredholmSplitting D) (Q : H.Patch D p₀ m) (hL : ∀ n, StronglyContAt (fun p => H.L n p m) p₀)
    {g : E m → F m} {φ : ∀ n, P → H.X n m → H.Y n m} (hg : Contracts (fun _ : P => g) (fun _ => D m) p₀) (hφ : ∀ n, Contracts (φ n) (fun p => H.L n p m) p₀) :
    ∃ B, 0 < B ∧ ∃ I : P → F m →L[ℝ] E m, (∀ᶠ p in 𝓝 p₀, ‖I p‖ ≤ B ∧ (∀ y, I p y ∈ E.levelSub s.X m) ∧ (∀ x ∈ E.levelSub s.X m, I p (H.op D p₀ p m x) = x) ∧
        (∀ c ∈ F.levelSub s.C m, I p c = 0) ∧ ∀ y, y - H.op D p₀ p m (I p y) ∈ F.levelSub s.C m) ∧
      ∀ ε > 0, ∃ r > 0, ∀ᶠ p in 𝓝 p₀, ∀ a : E m, ‖a‖ < r → ∀ x ∈ E.levelSub s.X m, ∀ x' ∈ E.levelSub s.X m, ‖x‖ < r → ‖x'‖ < r →
        ‖(x - I p (H.sec p₀ m g φ p (a + x))) - (x' - I p (H.sec p₀ m g φ p (a + x')))‖ ≤ ε * ‖x - x'‖ := by
  obtain ⟨⟨L⟩, ⟨R⟩⟩ := Q.exists_parametrices ⟨s⟩
  have key : ∀ (D' : ScOperator E F) (_ : D' = D), ∃ s' : ScFredholmSplitting D', s'.X = s.X ∧ s'.C = s.C := by
    rintro _ rfl; exact ⟨s, rfl, rfl⟩
  obtain ⟨s', h1, h2⟩ := key _ (H.op_self D p₀)
  rw [← h1, ← h2]
  exact Fredholm.contraction_form s' L R (H.strongly D p₀ hL) (Contracts.glue hg hφ)

end Necks

end SFT.Fredholm
