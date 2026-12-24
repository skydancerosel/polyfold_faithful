import SFT.Fredholm.NeckPatching
import GWMemoir.General.CoreParametrixAbstract

/-!
# Patching parametrices on finitely many pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 11.3 (stated there without proof); HWZ, *Applications of Polyfold Theory I*, Memoirs
AMS 248, no. 1179, §4.3–§4.5.

`T_p : E → F` is a family of sc-operators, `p` near `p₀`.  The surface is covered by finitely many pieces: the core, the nodes and the periodic orbits, glued or
not, and the punctures which are not paired.  All of them are treated alike: for each piece `n` there is a model operator `M_n` between Banach spaces of its own, with a
parametrix, and there are maps which read the elements of `E`, `F` on the piece and maps in the other direction.  The spaces of the pieces are independent of each
other, so every end may have its own weights, and the core may be a part of a closed surface with other sections.

* **`PieceModels`**: these data.  In contrast to `NeckModels` the models need not be invertible, and no operator on `E` is needed for the core.
* **`PieceModels.left`**, **`PieceModels.right`**: the uniform parametrices of `T_p`.
* **`PieceModels.uniform_estimate`**, `PieceModels.exists_subseq`: the a-priori estimate and the compactness along converging parameters.
* **`isScFredholm_of_pieces`**: `T_{p₀}` is sc-Fredholm, with an index which does not depend on the level.
* `exists_pieceModels_of_fredholm`: a single piece, for an sc-Fredholm operator.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Topology Filter Set Function Polyfold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Fredholm

universe u₁ u₂ u₃ u₄

variable {P : Type*} [TopologicalSpace P] {E F : ScBanach}

/-- **The models on finitely many pieces** `n ∈ 𝒩`, near `p₀`, on the levels `m` (spaces `X`, `Y`) and `m + 1` (spaces `X'`, `Y'`). -/
structure PieceModels (T : P → ScOperator E F) (p₀ : P) (m : ℕ)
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
  /-- Their parametrices. -/
  G : ∀ n, P → Y n →L[ℝ] X n
  /-- The parametrices on the next level. -/
  G' : ∀ n, P → Y' n →L[ℝ] X' n
  /-- The left remainders. -/
  KL : ∀ n, P → X n →L[ℝ] X' n
  /-- The right remainders. -/
  KR : ∀ n, P → Y n →L[ℝ] Y' n
  /-- The small left remainders. -/
  SL : ∀ n, P → X n →L[ℝ] X n
  /-- The small right remainders. -/
  SR : ∀ n, P → Y n →L[ℝ] Y n
  /-- Reading an element of `E` on the piece. -/
  a : ∀ n, P → E m →L[ℝ] X n
  /-- Reading an element of `F` on the piece. -/
  b : ∀ n, P → F m →L[ℝ] Y n
  /-- The same on the next level. -/
  b' : ∀ n, P → F (m + 1) →L[ℝ] Y' n
  /-- From the piece to `E`. -/
  e : ∀ n, P → X n →L[ℝ] E m
  /-- The same on the next level. -/
  e' : ∀ n, P → X' n →L[ℝ] E (m + 1)
  /-- From the piece to `F`. -/
  f : ∀ n, P → Y n →L[ℝ] F m
  /-- The same on the next level. -/
  f' : ∀ n, P → Y' n →L[ℝ] F (m + 1)
  /-- The commutators with the cut-off functions in `a`. -/
  Ka : ∀ n, P → E m →L[ℝ] Y' n
  /-- The commutators with the cut-off functions in `e`. -/
  Ke : ∀ n, P → X n →L[ℝ] F (m + 1)
  bdd_G : ∀ n, BddNear (G n) p₀
  bdd_G' : ∀ n, BddNear (G' n) p₀
  bdd_KL : ∀ n, BddNear (KL n) p₀
  bdd_KR : ∀ n, BddNear (KR n) p₀
  bdd_a : ∀ n, BddNear (a n) p₀
  bdd_b : ∀ n, BddNear (b n) p₀
  bdd_b' : ∀ n, BddNear (b' n) p₀
  bdd_e : ∀ n, BddNear (e n) p₀
  bdd_e' : ∀ n, BddNear (e' n) p₀
  bdd_f : ∀ n, BddNear (f n) p₀
  bdd_f' : ∀ n, BddNear (f' n) p₀
  bdd_Ka : ∀ n, BddNear (Ka n) p₀
  bdd_Ke : ∀ n, BddNear (Ke n) p₀
  small_SL : ∀ n, Tendsto (fun p => ‖SL n p‖) (𝓝 p₀) (𝓝 0)
  small_SR : ∀ n, Tendsto (fun p => ‖SR n p‖) (𝓝 p₀) (𝓝 0)
  SL_self : ∀ n, SL n p₀ = 0
  SR_self : ∀ n, SR n p₀ = 0
  G_M : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ x, G n p (M n p x) = x + SL n p x + ιX n (KL n p x)
  M_G : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ y, M n p (G n p y) = y + SR n p y + ιY n (KR n p y)
  incl_G : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ y, ιX n (G' n p y) = G n p (ιY n y)
  incl_b : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ y, ιY n (b' n p y) = b n p (F.incl m y)
  incl_e : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ x, E.incl m (e' n p x) = e n p (ιX n x)
  incl_f : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ y, F.incl m (f' n p y) = f n p (ιY n y)
  /-- `M_n` is `T_p`, read on the piece. -/
  M_a : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ x, M n p (a n p x) = b n p (T p m x) + ιY n (Ka n p x)
  /-- `T_p` is `M_n` on elements which are supported on the piece. -/
  T_e : ∀ n, ∀ᶠ p in 𝓝 p₀, ∀ x, T p m (e n p x) = f n p (M n p x) + F.incl m (Ke n p x)
  /-- An element is recovered from its readings. -/
  e_a : ∀ᶠ p in 𝓝 p₀, ∀ x, ∑ n, e n p (a n p x) = x
  f_b : ∀ᶠ p in 𝓝 p₀, ∀ y, ∑ n, f n p (b n p y) = y

/-- A finite sum of small families of operators is small. -/
theorem tendsto_norm_sum {𝒩 V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {p₀ : P} (s : Finset 𝒩)
    {A : 𝒩 → P → V →L[ℝ] W} (h : ∀ n, Tendsto (fun p => ‖A n p‖) (𝓝 p₀) (𝓝 0)) : Tendsto (fun p => ‖∑ n ∈ s, A n p‖) (𝓝 p₀) (𝓝 0) := by
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => norm_sum_le _ _) ?_
  simpa using tendsto_finsetSum s fun n _ => h n

namespace PieceModels

variable {T : P → ScOperator E F} {p₀ : P} {m : ℕ}
  {𝒩 : Type*} [Fintype 𝒩] {X : 𝒩 → Type u₁} {X' : 𝒩 → Type u₂} {Y : 𝒩 → Type u₃} {Y' : 𝒩 → Type u₄}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, NormedAddCommGroup (Y' n)] [∀ n, NormedSpace ℝ (Y' n)]
  (H : PieceModels T p₀ m 𝒩 X X' Y Y')

/-- The parametrix `∑_n e_n G_n b_n`. -/
def N (p : P) : F m →L[ℝ] E m := ∑ n, (H.e n p).comp ((H.G n p).comp (H.b n p))

theorem bdd_N : BddNear H.N p₀ := BddNear.sum _ fun n => (H.bdd_e n).comp ((H.bdd_G n).comp (H.bdd_b n))

include H in
/-- **The uniform left parametrix.** -/
theorem left : Nonempty (LeftParametrixAt T p₀ m) := by
  obtain ⟨C₁, h1⟩ := H.bdd_N
  obtain ⟨C₂, h2⟩ : BddNear (fun p => ∑ n, (H.e' n p).comp ((H.G' n p).comp (H.b' n p))) p₀ :=
    BddNear.sum _ fun n => (H.bdd_e' n).comp ((H.bdd_G' n).comp (H.bdd_b' n))
  obtain ⟨C₃, h3⟩ : BddNear (fun p => ∑ n, ((H.e' n p).comp ((H.KL n p).comp (H.a n p)) - (H.e' n p).comp ((H.G' n p).comp (H.Ka n p)))) p₀ :=
    BddNear.sum _ fun n => ((H.bdd_e' n).comp ((H.bdd_KL n).comp (H.bdd_a n))).sub ((H.bdd_e' n).comp ((H.bdd_G' n).comp (H.bdd_Ka n)))
  refine ⟨⟨max C₁ (max C₂ C₃), H.N, fun p => ∑ n, (H.e' n p).comp ((H.G' n p).comp (H.b' n p)),
    fun p => ∑ n, ((H.e' n p).comp ((H.KL n p).comp (H.a n p)) - (H.e' n p).comp ((H.G' n p).comp (H.Ka n p))),
    fun p => ∑ n, (H.e n p).comp ((H.SL n p).comp (H.a n p)), ?_, ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [h1, h2, h3] with p h1 h2 h3
    exact ⟨h1.trans (le_max_left _ _), h2.trans ((le_max_left _ _).trans (le_max_right _ _)), h3.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · filter_upwards [eventually_all.2 H.incl_G, eventually_all.2 H.incl_b, eventually_all.2 H.incl_e] with p h1 h2 h3 y
    simp only [N, sum_apply, ContinuousLinearMap.comp_apply, map_sum, h3, h1, h2]
  · filter_upwards [eventually_all.2 H.incl_G, eventually_all.2 H.incl_e, eventually_all.2 H.M_a, eventually_all.2 H.G_M, H.e_a] with p h1 h2 h3 h4 h5 x
    have key : ∀ n, H.e n p (H.G n p (H.b n p (T p m x))) = H.e n p (H.a n p x) + H.e n p (H.SL n p (H.a n p x)) +
        E.incl m (H.e' n p (H.KL n p (H.a n p x)) - H.e' n p (H.G' n p (H.Ka n p x))) := fun n => by
      rw [← sub_eq_iff_eq_add.2 (h3 n x), map_sub, h4, ← h1, map_sub, map_add, map_add, map_sub, h2, h2]
      abel
    simp only [N, sum_apply, ContinuousLinearMap.comp_apply, sub_apply, key, Finset.sum_add_distrib, map_sum, h5]
  · exact tendsto_norm_sum _ fun n => tendsto_comp_small (H.bdd_e n) (tendsto_small_comp (H.small_SL n) (H.bdd_a n))
  · simp only [H.SL_self]; simp

include H in
/-- **The uniform right parametrix.** -/
theorem right : Nonempty (RightParametrixAt T p₀ m) := by
  obtain ⟨C₁, h1⟩ := H.bdd_N
  obtain ⟨C₂, h2⟩ : BddNear (fun p => ∑ n, ((H.f' n p).comp ((H.KR n p).comp (H.b n p)) + (H.Ke n p).comp ((H.G n p).comp (H.b n p)))) p₀ :=
    BddNear.sum _ fun n => ((H.bdd_f' n).comp ((H.bdd_KR n).comp (H.bdd_b n))).add ((H.bdd_Ke n).comp ((H.bdd_G n).comp (H.bdd_b n)))
  refine ⟨⟨max C₁ C₂, H.N, fun p => ∑ n, ((H.f' n p).comp ((H.KR n p).comp (H.b n p)) + (H.Ke n p).comp ((H.G n p).comp (H.b n p))),
    fun p => ∑ n, (H.f n p).comp ((H.SR n p).comp (H.b n p)), ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [h1, h2] with p h1 h2 using ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  · filter_upwards [eventually_all.2 H.incl_f, eventually_all.2 H.T_e, eventually_all.2 H.M_G, H.f_b] with p h1 h2 h3 h4 y
    have key : ∀ n, T p m (H.e n p (H.G n p (H.b n p y))) = H.f n p (H.b n p y) + H.f n p (H.SR n p (H.b n p y)) +
        F.incl m (H.f' n p (H.KR n p (H.b n p y)) + H.Ke n p (H.G n p (H.b n p y))) := fun n => by
      rw [h2, h3, map_add, map_add, map_add, h1]; abel
    simp only [N, sum_apply, ContinuousLinearMap.comp_apply, add_apply, map_sum, map_add, key, Finset.sum_add_distrib, h4]
  · exact tendsto_norm_sum _ fun n => tendsto_comp_small (H.bdd_f n) (tendsto_small_comp (H.small_SR n) (H.bdd_b n))
  · simp only [H.SR_self]; simp

include H in
/-- **The a-priori estimate**, uniformly in `p`. -/
theorem uniform_estimate : ∃ (K : P → E m →L[ℝ] E (m + 1)) (C : ℝ), BddNear K p₀ ∧ 0 < C ∧
    ∀ᶠ p in 𝓝 p₀, ∀ x, ‖x‖ ≤ C * (‖T p m x‖ + ‖E.incl m (K p x)‖) := by
  obtain ⟨L⟩ := H.left
  obtain ⟨C, h0, h1⟩ := L.exists_estimate
  exact ⟨L.K, C, ⟨L.C, L.bound.mono fun _ h => h.2.2⟩, h0, h1⟩

include H in
/-- **Compactness** along converging parameters: if `T_{p_j} h_j = y_j + z_j`, `h_j` bounded in `E_m`, `y_j → 0` in `F_m` and `z_j` bounded in `F_{m+1}`, then
`h_j` has a convergent subsequence in `E_m`. -/
theorem exists_subseq {p : ℕ → P} (hp : Tendsto p atTop (𝓝 p₀)) {h : ℕ → E m} {B : ℝ} (hh : ∀ j, ‖h j‖ ≤ B) {y : ℕ → F m}
    (hy : Tendsto y atTop (𝓝 0)) {z : ℕ → F (m + 1)} (hz : ∀ j, ‖z j‖ ≤ B) (hT : ∀ j, T (p j) m (h j) = y j + F.incl m (z j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h₀, Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  obtain ⟨L⟩ := H.left
  exact L.exists_subseq hp hh hy hz hT

end PieceModels

/-- **`T_{p₀}` is sc-Fredholm**, and the index does not depend on the level; the pieces may depend on the level. -/
theorem isScFredholm_of_pieces {T : P → ScOperator E F} {p₀ : P} (hL : ∀ m, Nonempty (LeftParametrixAt T p₀ m)) (hR : Nonempty (RightParametrixAt T p₀ 0)) :
    IsScFredholm (T p₀) ∧ ∀ m, (T p₀ m).IsFredholm ∧ fredholmIndex (T p₀ m) = fredholmIndex (T p₀ 0) :=
  isScFredholm_of_parametrixAt (fun m => (hL m).some) hR.some

/-- **Example, and the case of the core**: an sc-Fredholm operator `D` is a model with one piece for the constant family. -/
theorem exists_pieceModels_of_fredholm {D : ScOperator E F} (hD : IsScFredholm D) (p₀ : P) (m : ℕ) :
    Nonempty (PieceModels (fun _ : P => D) p₀ m Unit (fun _ => E m) (fun _ => E (m + 1)) (fun _ => F m) fun _ => F (m + 1)) := by
  obtain ⟨Q, hQ⟩ := exists_scParametrix hD
  obtain ⟨⟨KL, hL⟩, KR, hR⟩ := hQ m
  have c : ∀ {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W), BddNear (fun _ : P => A) p₀ :=
    fun A => BddNear.const A
  exact ⟨{
    ιX := fun _ => E.incl m, ιY := fun _ => F.incl m, M := fun _ _ => D m, G := fun _ _ => Q m, G' := fun _ _ => Q (m + 1)
    KL := fun _ _ => KL, KR := fun _ _ => KR, SL := fun _ _ => 0, SR := fun _ _ => 0
    a := fun _ _ => ContinuousLinearMap.id ℝ _, b := fun _ _ => ContinuousLinearMap.id ℝ _, b' := fun _ _ => ContinuousLinearMap.id ℝ _
    e := fun _ _ => ContinuousLinearMap.id ℝ _, e' := fun _ _ => ContinuousLinearMap.id ℝ _
    f := fun _ _ => ContinuousLinearMap.id ℝ _, f' := fun _ _ => ContinuousLinearMap.id ℝ _, Ka := fun _ _ => 0, Ke := fun _ _ => 0
    bdd_G := fun _ => c _, bdd_G' := fun _ => c _, bdd_KL := fun _ => c _, bdd_KR := fun _ => c _, bdd_a := fun _ => c _, bdd_b := fun _ => c _
    bdd_b' := fun _ => c _, bdd_e := fun _ => c _, bdd_e' := fun _ => c _, bdd_f := fun _ => c _, bdd_f' := fun _ => c _, bdd_Ka := fun _ => c _
    bdd_Ke := fun _ => c _, small_SL := fun _ => by simp, small_SR := fun _ => by simp, SL_self := fun _ => rfl, SR_self := fun _ => rfl
    G_M := fun _ => Eventually.of_forall fun _ x => by simpa using hL x
    M_G := fun _ => Eventually.of_forall fun _ y => by simpa using hR y
    incl_G := fun _ => Eventually.of_forall fun _ y => Q.incl_comm m y
    incl_b := fun _ => Eventually.of_forall fun _ _ => rfl
    incl_e := fun _ => Eventually.of_forall fun _ _ => rfl
    incl_f := fun _ => Eventually.of_forall fun _ _ => rfl
    M_a := fun _ => Eventually.of_forall fun _ x => by simp
    T_e := fun _ => Eventually.of_forall fun _ x => by simp
    e_a := Eventually.of_forall fun _ x => by simp
    f_b := Eventually.of_forall fun _ y => by simp }⟩

end SFT.Fredholm
