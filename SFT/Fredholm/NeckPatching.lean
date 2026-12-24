import GWMemoir.General.GluedLinearPatching

/-!
# Patching the inverses on finitely many necks with a parametrix on the core

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 11.3 (stated there without proof); the argument for
nodes is HWZ, *Applications of Polyfold Theory I*, §4.3–§4.5.  `T_p : E → F` is a family of sc-operators, `p` near `p₀`; `p`
contains the gluing parameters, and `p₀` may be a point where necks are broken.

* `NeckModels T p₀ m σE σF`: finitely many necks `n`, nodes and periodic orbits alike.  For each neck there is a model
  operator `M_n` with inverses `G_n` bounded uniformly in `p` on two levels (for a periodic orbit: `neck_inverse` in
  `SFT.Fredholm.NeckInverse`; for a node the same with `S = 0`), maps `a_n`, `b_n` which read elements of `E`, `F` on the neck,
  and maps `e_n`, `f_n` in the other direction.  Everything holds up to operators which raise the level (commutators with
  cut-off functions).
* **`NeckModels.neckParametrix`**: the parametrix on the union of the necks, in the form of `GWMemoir.General.NeckParametrix`.
* **`exists_uniform_estimate`**: with a parametrix on the core, `‖h‖_m ≤ C (‖T_p h‖_m + ‖K_p h‖_m)` with `K_p : E_m → E_{m+1}` bounded,
  uniformly in `p`; **`exists_convergent_subseq`**: the compactness along converging parameters.
* **`isScFredholm_of_necks`**: `T_{p₀}` is sc-Fredholm, and its index does not depend on the level.
* `NeckModels.left`, `NeckModels.right`: the case in which the necks cover everything.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Topology Filter Set Polyfold GWMemoir.General

noncomputable section

namespace SFT.Fredholm

universe u₁ u₂ u₃ u₄

variable {P : Type*} [TopologicalSpace P] {E F : ScBanach}

theorem _root_.GWMemoir.General.BddNear.sum {𝒩 V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p₀ : P} (s : Finset 𝒩) {A : 𝒩 → P → V →L[ℝ] W}
    (h : ∀ n, BddNear (A n) p₀) : BddNear (fun p => ∑ n ∈ s, A n p) p₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BddNear.const (p₀ := p₀) (0 : V →L[ℝ] W)
  | insert n s hn ih => simpa only [Finset.sum_insert hn] using (h n).add ih

/-- **The models on finitely many necks** `n ∈ 𝒩`, near `p₀`, on the levels `m` (spaces `X`, `Y`) and `m + 1` (spaces `X'`,
`Y'`).  `σE`, `σF` are the cut-off functions of the necks. -/
structure NeckModels (T : P → ScOperator E F) (p₀ : P) (m : ℕ) (σE : E m →L[ℝ] E m) (σF : F m →L[ℝ] F m)
    (𝒩 : Type*) [Fintype 𝒩] (X : 𝒩 → Type u₁) (X' : 𝒩 → Type u₂) (Y : 𝒩 → Type u₃) (Y' : 𝒩 → Type u₄)
    [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)]
    [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, NormedAddCommGroup (Y' n)] [∀ n, NormedSpace ℝ (Y' n)]
    where
  /-- The inclusions of the levels. -/
  ιX : ∀ n, X' n →L[ℝ] X n
  /-- The inclusions of the levels. -/
  ιY : ∀ n, Y' n →L[ℝ] Y n
  /-- The model operators. -/
  M : ∀ n, P → X n →L[ℝ] Y n
  /-- Their inverses. -/
  G : ∀ n, P → Y n →L[ℝ] X n
  /-- The inverses on the next level. -/
  G' : ∀ n, P → Y' n →L[ℝ] X' n
  /-- Reading an element of `E` on the neck. -/
  a : ∀ n, P → E m →L[ℝ] X n
  /-- Reading an element of `F` on the neck. -/
  b : ∀ n, P → F m →L[ℝ] Y n
  /-- The same on the next level. -/
  b' : ∀ n, P → F (m + 1) →L[ℝ] Y' n
  /-- From the neck to `E`. -/
  e : ∀ n, P → X n →L[ℝ] E m
  /-- The same on the next level. -/
  e' : ∀ n, P → X' n →L[ℝ] E (m + 1)
  /-- From the neck to `F`. -/
  f : ∀ n, P → Y n →L[ℝ] F m
  /-- The commutators with the cut-off functions in `a`. -/
  Ka : ∀ n, P → E m →L[ℝ] Y' n
  /-- The commutators with the cut-off functions in `e`. -/
  Ke : ∀ n, P → X n →L[ℝ] F (m + 1)
  bdd_G : ∀ n, BddNear (G n) p₀
  bdd_G' : ∀ n, BddNear (G' n) p₀
  bdd_b : ∀ n, BddNear (b n) p₀
  bdd_b' : ∀ n, BddNear (b' n) p₀
  bdd_e : ∀ n, BddNear (e n) p₀
  bdd_e' : ∀ n, BddNear (e' n) p₀
  bdd_Ka : ∀ n, BddNear (Ka n) p₀
  bdd_Ke : ∀ n, BddNear (Ke n) p₀
  G_M : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ x, G n p (M n p x) = x
  M_G : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ y, M n p (G n p y) = y
  incl_G : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ y, ιX n (G' n p y) = G n p (ιY n y)
  incl_b : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ y, ιY n (b' n p y) = b n p (F.incl m y)
  incl_e : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ x, E.incl m (e' n p x) = e n p (ιX n x)
  /-- `M_n` is `T_p`, read on the neck. -/
  M_a : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ x, M n p (a n p x) = b n p (T p m x) + ιY n (Ka n p x)
  /-- `T_p` is `M_n` on elements which are supported on the neck. -/
  T_e : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ x, T p m (e n p x) = f n p (M n p x) + F.incl m (Ke n p x)
  /-- An element supported on the necks is recovered from its readings. -/
  e_a : ∀ᶠ p in 𝓝 p₀, ∀ x, ∑ n, e n p (a n p (σE x)) = σE x
  f_b : ∀ᶠ p in 𝓝 p₀, ∀ y, ∑ n, f n p (b n p (σF y)) = σF y

namespace NeckModels

variable {T : P → ScOperator E F} {p₀ : P} {m : ℕ} {σE : E m →L[ℝ] E m} {σF : F m →L[ℝ] F m}
  {𝒩 : Type*} [Fintype 𝒩] {X : 𝒩 → Type u₁} {X' : 𝒩 → Type u₂} {Y : 𝒩 → Type u₃} {Y' : 𝒩 → Type u₄}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, NormedAddCommGroup (Y' n)] [∀ n, NormedSpace ℝ (Y' n)]
  (H : NeckModels T p₀ m σE σF 𝒩 X X' Y Y')

/-- The parametrix `∑_n e_n G_n b_n`. -/
def N (p : P) : F m →L[ℝ] E m := ∑ n, (H.e n p).comp ((H.G n p).comp (H.b n p))

/-- The parametrix on the next level. -/
def N' (p : P) : F (m + 1) →L[ℝ] E (m + 1) := ∑ n, (H.e' n p).comp ((H.G' n p).comp (H.b' n p))

/-- The left remainder. -/
def KL (p : P) : E m →L[ℝ] E (m + 1) := -∑ n, (H.e' n p).comp ((H.G' n p).comp (H.Ka n p))

/-- The right remainder. -/
def KR (p : P) : F m →L[ℝ] F (m + 1) := ∑ n, (H.Ke n p).comp ((H.G n p).comp (H.b n p))

theorem N_apply (p : P) (y : F m) : H.N p y = ∑ n, H.e n p (H.G n p (H.b n p y)) := by simp [N]

theorem N'_apply (p : P) (y : F (m + 1)) : H.N' p y = ∑ n, H.e' n p (H.G' n p (H.b' n p y)) := by simp [N']

theorem bdd_N : BddNear H.N p₀ := BddNear.sum _ fun n => (H.bdd_e n).comp ((H.bdd_G n).comp (H.bdd_b n))

theorem bdd_N' : BddNear H.N' p₀ := BddNear.sum _ fun n => (H.bdd_e' n).comp ((H.bdd_G' n).comp (H.bdd_b' n))

theorem bdd_KL : BddNear H.KL p₀ :=
  (BddNear.sum _ fun n => (H.bdd_e' n).comp ((H.bdd_G' n).comp (H.bdd_Ka n))).neg

theorem bdd_KR : BddNear H.KR p₀ := BddNear.sum _ fun n => (H.bdd_Ke n).comp ((H.bdd_G n).comp (H.bdd_b n))

theorem incl_N : ∀ᶠ p in 𝓝 p₀, ∀ y, E.incl m (H.N' p y) = H.N p (F.incl m y) := by
  filter_upwards [eventually_all.2 H.incl_G, eventually_all.2 H.incl_b, eventually_all.2 H.incl_e] with p h1 h2 h3 y
  rw [N_apply, N'_apply, map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [h3, h1, h2]

/-- `N_p T_p x = x + K_p x` for `x` supported on the necks. -/
theorem N_T : ∀ᶠ p in 𝓝 p₀, ∀ x, H.N p (T p m (σE x)) = σE x + E.incl m (H.KL p (σE x)) := by
  filter_upwards [eventually_all.2 H.G_M, eventually_all.2 H.incl_G, eventually_all.2 H.incl_e, eventually_all.2 H.M_a,
    H.e_a] with p h1 h2 h3 h4 h5 x
  have e1 : ∀ n, H.b n p (T p m (σE x)) = H.M n p (H.a n p (σE x)) - H.ιY n (H.Ka n p (σE x)) := fun n => by
    rw [h4 n]; abel
  have e2 : E.incl m (H.KL p (σE x)) = -∑ n, H.e n p (H.G n p (H.ιY n (H.Ka n p (σE x)))) := by
    simp only [KL, neg_apply, sum_apply, ContinuousLinearMap.comp_apply, map_neg, map_sum, h3, h2]
  rw [N_apply, e2]
  simp only [e1, map_sub, h1, Finset.sum_sub_distrib, h5]
  abel

/-- `T_p N_p y = y + K_p y` for `y` supported on the necks. -/
theorem T_N : ∀ᶠ p in 𝓝 p₀, ∀ y, T p m (H.N p (σF y)) = σF y + F.incl m (H.KR p (σF y)) := by
  filter_upwards [eventually_all.2 H.M_G, eventually_all.2 H.T_e, H.f_b] with p h1 h2 h3 y
  have e2 : F.incl m (H.KR p (σF y)) = ∑ n, F.incl m (H.Ke n p (H.G n p (H.b n p (σF y)))) := by
    simp only [KR, sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  rw [N_apply, map_sum, e2]
  simp only [h2, h1, Finset.sum_add_distrib, h3]

end NeckModels

section Patch

variable {T : P → ScOperator E F} {p₀ : P} {m : ℕ} {Z : CutPair E F}
  {𝒩 : Type*} [Fintype 𝒩] {X : 𝒩 → Type u₁} {X' : 𝒩 → Type u₂} {Y : 𝒩 → Type u₃} {Y' : 𝒩 → Type u₄}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, NormedAddCommGroup (Y' n)] [∀ n, NormedSpace ℝ (Y' n)]

/-- **The parametrix on the necks**, if `T_p` commutes with the cut-off function up to operators which raise the level. -/
def NeckModels.neckParametrix (H : NeckModels T p₀ m (Z.σE m) (Z.σF m) 𝒩 X X' Y Y') (Cσ : P → E m →L[ℝ] F (m + 1))
    (bC : BddNear Cσ p₀) (hC : ∀ᶠ p in 𝓝 p₀, ∀ x, T p m (Z.σE m x) = Z.σF m (T p m x) + F.incl m (Cσ p x)) :
    NeckParametrix T p₀ m Z where
  N := H.N
  N' := H.N'
  KL p := (H.KL p).comp (Z.σE m)
  KR p := (H.KR p).comp (Z.σF m)
  Cσ := Cσ
  bdd_N := H.bdd_N
  bdd_N' := H.bdd_N'
  bdd_KL := H.bdd_KL.comp (BddNear.const _)
  bdd_KR := H.bdd_KR.comp (BddNear.const _)
  bdd_Cσ := bC
  incl_N := H.incl_N
  comm := hC
  left_inv := H.N_T
  right_inv := H.T_N

/-- **The uniform estimate** (HWZ, §4.4): with a parametrix on the core and the models on the necks, there are operators
`K_p : E_m → E_{m+1}`, bounded independently of `p`, and `C` with `‖h‖_m ≤ C (‖T_p h‖_m + ‖K_p h‖_m)` for all `p` near `p₀`. -/
theorem exists_uniform_estimate (Co : CoreParametrix T p₀ m Z) (Ne : NeckParametrix T p₀ m Z) :
    ∃ (K : P → E m →L[ℝ] E (m + 1)) (C : ℝ), 0 < C ∧ BddNear K p₀ ∧
      ∀ᶠ p in 𝓝 p₀, ∀ h : E m, ‖h‖ ≤ C * (‖T p m h‖ + ‖E.incl m (K p h)‖) := by
  obtain ⟨L⟩ := exists_leftParametrixAt Co Ne
  obtain ⟨C, hC, h⟩ := L.exists_estimate
  exact ⟨L.K, C, hC, ⟨L.C, L.bound.mono fun _ h => h.2.2⟩, h⟩

/-- **Compactness along converging parameters** (HWZ, Proposition 4.23, third part, for the linear family): if `p_j → p₀` — the
limit may be a parameter at which necks are broken —, `h_j` is bounded in `E_m` and `T_{p_j} h_j = y_j + z_j` with `y_j → 0`
in `F_m` and `z_j` bounded in `F_{m+1}`, then a subsequence of `h_j` converges in `E_m`. -/
theorem exists_convergent_subseq (Co : CoreParametrix T p₀ m Z) (Ne : NeckParametrix T p₀ m Z) {p : ℕ → P}
    (hp : Tendsto p atTop (𝓝 p₀)) {h : ℕ → E m} {B : ℝ} (hh : ∀ j, ‖h j‖ ≤ B) {y : ℕ → F m}
    (hy : Tendsto y atTop (𝓝 0)) {z : ℕ → F (m + 1)} (hz : ∀ j, ‖z j‖ ≤ B)
    (hT : ∀ j, T (p j) m (h j) = y j + F.incl m (z j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h₀, Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  obtain ⟨L⟩ := exists_leftParametrixAt Co Ne
  exact L.exists_subseq hp hh hy hz hT

end Patch

/-- **sc-Fredholm, with an index which does not depend on the level.** -/
theorem isScFredholm_of_necks {T : P → ScOperator E F} {p₀ : P} {Z : ℕ → CutPair E F}
    (Co : ∀ m, CoreParametrix T p₀ m (Z m)) (Ne : ∀ m, NeckParametrix T p₀ m (Z m)) : IsScFredholm (T p₀) ∧
      ∀ m, (T p₀ m).IsFredholm ∧ fredholmIndex (T p₀ m) = fredholmIndex (T p₀ 0) := by
  obtain ⟨R⟩ := exists_rightParametrixAt (Co 0) (Ne 0)
  exact isScFredholm_of_parametrixAt (fun m => (exists_leftParametrixAt (Co m) (Ne m)).some) R

/-! ### Necks which cover everything -/

namespace NeckModels

variable {T : P → ScOperator E F} {p₀ : P} {m : ℕ}
  {𝒩 : Type*} [Fintype 𝒩] {X : 𝒩 → Type u₁} {X' : 𝒩 → Type u₂} {Y : 𝒩 → Type u₃} {Y' : 𝒩 → Type u₄}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, NormedAddCommGroup (Y' n)] [∀ n, NormedSpace ℝ (Y' n)]
  (H : NeckModels T p₀ m (ContinuousLinearMap.id ℝ (E m)) (ContinuousLinearMap.id ℝ (F m)) 𝒩 X X' Y Y')

include H in
/-- The uniform left parametrix, if there is no core. -/
theorem left : Nonempty (LeftParametrixAt T p₀ m) := by
  obtain ⟨C₁, h1⟩ := H.bdd_N
  obtain ⟨C₂, h2⟩ := H.bdd_N'
  obtain ⟨C₃, h3⟩ := H.bdd_KL
  refine ⟨⟨max C₁ (max C₂ C₃), H.N, H.N', H.KL, fun _ => 0, ?_, H.incl_N, ?_, by simp, rfl⟩⟩
  · filter_upwards [h1, h2, h3] with p h1 h2 h3
    exact ⟨h1.trans (le_max_left _ _), h2.trans ((le_max_left _ _).trans (le_max_right _ _)),
      h3.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · filter_upwards [H.N_T] with p h x
    rw [zero_apply, add_zero]; exact h x

include H in
/-- The uniform right parametrix, if there is no core. -/
theorem right : Nonempty (RightParametrixAt T p₀ m) := by
  obtain ⟨C₁, h1⟩ := H.bdd_N
  obtain ⟨C₂, h2⟩ := H.bdd_KR
  refine ⟨⟨max C₁ C₂, H.N, H.KR, fun _ => 0, ?_, ?_, by simp, rfl⟩⟩
  · filter_upwards [h1, h2] with p h1 h2
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  · filter_upwards [H.T_N] with p h y
    rw [zero_apply, add_zero]; exact h y

end NeckModels

end SFT.Fredholm
