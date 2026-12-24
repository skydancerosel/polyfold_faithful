import SFT.Fredholm.PiecePatching

/-!
# Local parametrices and their sum

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 11.3 (stated there without proof); HWZ, *Applications of Polyfold Theory I*, Memoirs
AMS 248, no. 1179, §4.3–§4.5.

`T_p : E → F` is a family of sc-operators, `p` near `p₀`. A local parametrix belongs to a pair `c`, `c'` of operators on `E_m`, `F_m`, for example the multiplication
with a cut-off function: `N T = c + small + (raises the level)`, `T N = c' + small + (raises the level)`.

* **`LocalPar`**: these data. `LocalPar.fixed`: for one operator, without small remainders. `LocalPar.finite`: `N = 0`, for a projection onto smooth points.
* **`exists_parametrices_of_sum`**: finitely many local parametrices with `∑ c_n = 1`, `∑ c'_n = 1` give the uniform left and right parametrix.
* **`isScFredholm_of_localPar`**: `T_{p₀}` is sc-Fredholm and its index does not depend on the level.
* **`isScFredholm_add_const`**: `(z, h) ↦ D h + L z` for `z` in a space of finite dimension.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Topology Filter Set Function Polyfold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Fredholm

variable {P : Type*} [TopologicalSpace P] {E F : ScBanach}

/-- **A local parametrix** on level `m` near `p₀`, for the operators `c` on `E_m` and `c'` on `F_m`. -/
structure LocalPar (T : P → ScOperator E F) (p₀ : P) (m : ℕ) (c : P → E m →L[ℝ] E m) (c' : P → F m →L[ℝ] F m) where
  N : P → F m →L[ℝ] E m
  /-- the same on the next level -/
  N' : P → F (m + 1) →L[ℝ] E (m + 1)
  K : P → E m →L[ℝ] E (m + 1)
  R : P → F m →L[ℝ] F (m + 1)
  SL : P → E m →L[ℝ] E m
  SR : P → F m →L[ℝ] F m
  bdd_N : BddNear N p₀
  bdd_N' : BddNear N' p₀
  bdd_K : BddNear K p₀
  bdd_R : BddNear R p₀
  small_SL : Tendsto (fun p => ‖SL p‖) (𝓝 p₀) (𝓝 0)
  small_SR : Tendsto (fun p => ‖SR p‖) (𝓝 p₀) (𝓝 0)
  SL_self : SL p₀ = 0
  SR_self : SR p₀ = 0
  incl_N : ∀ᶠ p in 𝓝 p₀, ∀ y, E.incl m (N' p y) = N p (F.incl m y)
  left : ∀ᶠ p in 𝓝 p₀, ∀ x, N p (T p m x) = c p x + SL p x + E.incl m (K p x)
  right : ∀ᶠ p in 𝓝 p₀, ∀ y, T p m (N p y) = c' p y + SR p y + F.incl m (R p y)

/-- One operator: no small remainders. -/
def LocalPar.fixed {T : ScOperator E F} {m : ℕ} {c : E m →L[ℝ] E m} {c' : F m →L[ℝ] F m} (p₀ : P) (N : F m →L[ℝ] E m) (N' : F (m + 1) →L[ℝ] E (m + 1))
    (K : E m →L[ℝ] E (m + 1)) (R : F m →L[ℝ] F (m + 1)) (h1 : ∀ y, E.incl m (N' y) = N (F.incl m y)) (h2 : ∀ x, N (T m x) = c x + E.incl m (K x))
    (h3 : ∀ y, T m (N y) = c' y + F.incl m (R y)) : LocalPar (fun _ : P => T) p₀ m (fun _ => c) (fun _ => c') where
  N _ := N
  N' _ := N'
  K _ := K
  R _ := R
  SL _ := 0
  SR _ := 0
  bdd_N := BddNear.const _
  bdd_N' := BddNear.const _
  bdd_K := BddNear.const _
  bdd_R := BddNear.const _
  small_SL := by simp
  small_SR := by simp
  SL_self := rfl
  SR_self := rfl
  incl_N := Eventually.of_forall fun _ => h1
  left := Eventually.of_forall fun _ x => by simpa using h2 x
  right := Eventually.of_forall fun _ y => by simpa using h3 y

/-- `N = 0`: an operator `c` with values in the next level, for example a projection onto a space of smooth points, has a parametrix with `c' = 0`. -/
def LocalPar.finite {T : ScOperator E F} {m : ℕ} {c : E m →L[ℝ] E m} (p₀ : P) (K : E m →L[ℝ] E (m + 1)) (h : ∀ x, E.incl m (K x) = c x) :
    LocalPar (fun _ : P => T) p₀ m (fun _ => c) (fun _ => 0) :=
  .fixed p₀ 0 0 (-K) 0 (fun _ => by simp) (fun x => by simp [h]) (fun _ => by simp)

variable {𝒩 : Type*} [Fintype 𝒩]

/-- **The sum of local parametrices.** -/
theorem exists_parametrices_of_sum {T : P → ScOperator E F} {p₀ : P} {m : ℕ} {c : 𝒩 → P → E m →L[ℝ] E m} {c' : 𝒩 → P → F m →L[ℝ] F m}
    (H : ∀ n, LocalPar T p₀ m (c n) (c' n)) (h1 : ∀ᶠ p in 𝓝 p₀, ∀ x, ∑ n, c n p x = x) (h2 : ∀ᶠ p in 𝓝 p₀, ∀ y, ∑ n, c' n p y = y) :
    Nonempty (LeftParametrixAt T p₀ m) ∧ Nonempty (RightParametrixAt T p₀ m) := by
  obtain ⟨C₁, b1⟩ := BddNear.sum Finset.univ fun n => (H n).bdd_N
  obtain ⟨C₂, b2⟩ := BddNear.sum Finset.univ fun n => (H n).bdd_N'
  obtain ⟨C₃, b3⟩ := BddNear.sum Finset.univ fun n => (H n).bdd_K
  obtain ⟨C₄, b4⟩ := BddNear.sum Finset.univ fun n => (H n).bdd_R
  constructor
  · refine ⟨⟨max C₁ (max C₂ C₃), fun p => ∑ n, (H n).N p, fun p => ∑ n, (H n).N' p, fun p => ∑ n, (H n).K p, fun p => ∑ n, (H n).SL p, ?_, ?_, ?_,
      tendsto_norm_sum _ fun n => (H n).small_SL, by simp [(H _).SL_self]⟩⟩
    · filter_upwards [b1, b2, b3] with p h1 h2 h3
      exact ⟨h1.trans (le_max_left _ _), h2.trans ((le_max_left _ _).trans (le_max_right _ _)), h3.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    · filter_upwards [eventually_all.2 fun n => (H n).incl_N] with p h y
      simp only [sum_apply, map_sum, h]
    · filter_upwards [eventually_all.2 fun n => (H n).left, h1] with p h h' x
      simp only [sum_apply, map_sum, h, Finset.sum_add_distrib, h']
  · refine ⟨⟨max C₁ C₄, fun p => ∑ n, (H n).N p, fun p => ∑ n, (H n).R p, fun p => ∑ n, (H n).SR p, ?_, ?_,
      tendsto_norm_sum _ fun n => (H n).small_SR, by simp [(H _).SR_self]⟩⟩
    · filter_upwards [b1, b4] with p h1 h2 using ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
    · filter_upwards [eventually_all.2 fun n => (H n).right, h2] with p h h' y
      simp only [sum_apply, map_sum, h, Finset.sum_add_distrib, h']

/-- **An operator with local parametrices is sc-Fredholm**, with an index which does not depend on the level. -/
theorem isScFredholm_of_localPar {T : ScOperator E F} {c : ∀ m, 𝒩 → E m →L[ℝ] E m} {c' : ∀ m, 𝒩 → F m →L[ℝ] F m}
    (H : ∀ m n, Nonempty (LocalPar (fun _ : Unit => T) () m (fun _ => c m n) (fun _ => c' m n))) (h1 : ∀ m x, ∑ n, c m n x = x) (h2 : ∀ m y, ∑ n, c' m n y = y) :
    IsScFredholm T ∧ ∀ m, (T m).IsFredholm ∧ fredholmIndex (T m) = fredholmIndex (T 0) := by
  have key := fun m => exists_parametrices_of_sum (fun n => (H m n).some) (Eventually.of_forall fun _ => h1 m) (Eventually.of_forall fun _ => h2 m)
  exact isScFredholm_of_pieces (T := fun _ : Unit => T) (p₀ := ()) (fun m => (key m).1) (key 0).2

/-- **A summand of finite dimension in the domain.** -/
theorem isScFredholm_add_const {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {D : ScOperator E F} (hD : IsScFredholm D)
    (L : ScOperator (ScBanach.const C) F) {T : ScOperator ((ScBanach.const C).prod E) F} (hT : ∀ m (z : C) (v : E m), T m (z, v) = D m v + L m z) :
    IsScFredholm T ∧ ∀ m, (T m).IsFredholm ∧ fredholmIndex (T m) = fredholmIndex (T 0) := by
  obtain ⟨Q, hQ⟩ := exists_scParametrix hD
  have ci : ∀ m (z : C), (ScBanach.const C).incl m z = z := fun m z => rfl
  have hL : ∀ m (z : C), F.incl m (L (m + 1) z) = L m z := fun m z => (L.incl_comm m z).trans (congrArg (L m) (ci m z))
  have pi : ∀ m (z : C) (v : E (m + 1)), ((ScBanach.const C).prod E).incl m (z, v) = (z, E.incl m v) := fun m z v => rfl
  have key : ∀ m, Nonempty (LocalPar (fun _ : Unit => T) () m (fun _ => ContinuousLinearMap.id ℝ _) (fun _ => ContinuousLinearMap.id ℝ _)) := fun m => by
    obtain ⟨⟨KL, h1⟩, KR, h2⟩ := hQ m
    refine ⟨.fixed () ((0 : F m →L[ℝ] C).prod (Q m)) ((0 : F (m + 1) →L[ℝ] C).prod (Q (m + 1)))
      ((-ContinuousLinearMap.fst ℝ C (E m)).prod (KL ∘L ContinuousLinearMap.snd ℝ C (E m) + Q (m + 1) ∘L L (m + 1) ∘L ContinuousLinearMap.fst ℝ C (E m))) KR
      (fun y => ?_) ?_ fun y => ?_⟩
    · exact (pi m 0 (Q (m + 1) y)).trans (congrArg (Prod.mk (0 : C)) (Q.incl_comm m y))
    · rintro ⟨z, v⟩
      have e1 : Q m (T m (z, v)) = v + E.incl m (KL v + Q (m + 1) (L (m + 1) z)) := by
        rw [hT, map_add, h1, map_add, Q.incl_comm, hL]; abel
      refine (congrArg (Prod.mk (0 : C)) e1).trans ?_
      refine Eq.trans ?_ (congrArg ((z, v) + ·) (pi m (-z) (KL v + Q (m + 1) (L (m + 1) z))).symm)
      exact Prod.ext (add_neg_cancel z).symm rfl
    · refine (hT m 0 (Q m y)).trans ?_
      rw [map_zero, add_zero]; exact h2 y
  exact isScFredholm_of_localPar (𝒩 := Unit) (fun m _ => key m) (fun m x => by simp) (fun m y => by simp)

end SFT.Fredholm
