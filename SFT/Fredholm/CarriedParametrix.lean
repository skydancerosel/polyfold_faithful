import SFT.Fredholm.LocalParametrix

/-!
# Carrying local parametrices from the pieces to a surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 11.3 (stated there without proof); HWZ, *Applications of Polyfold Theory I*, Memoirs
AMS 248, no. 1179, §4.3–§4.5.

`T_p : E → F` is a family of operators on a surface, `L_p : E' → F'` a family on one piece: a neck, glued or not, or the whole surface with the operator without
gluing. Restrictions `a : E → E'`, `b : F → F'` and extensions `e : E' → E`, `f : F' → F`, for example by cut-off functions, compare the two families.

* **`Nearly A p₀`**: the family `A_p : V → F_m` is the sum of a family which tends to `0` in norm for `p → p₀`, with the value `0` at `p₀`, and of a family which is
  bounded with values in `F_{m+1}`. These are the remainders which are allowed in a parametrix; `Nearly.add`, `comp_right`, `comp_left`.
* `LocalPar.of_nearly`: a local parametrix from remainders of this kind.
* **`LocalPar.carry`**: if `b T_p - L_p a` and `T_p e - f L_p` are such remainders, a local parametrix `N_p` of `L_p` for `c`, `c'` gives the local parametrix `e N_p b` of
  `T_p` for `e c a`, `f c' b`.
* `LocalPar.whole`: an sc-Fredholm operator has a local parametrix for `c = c' = 1`. With `carry` this gives the core: `a`, `b` multiply with a cut-off function which
  vanishes far out on the necks, `L_p` is the operator without gluing, and nothing about its construction is used.
* `LocalPar.comap`: change of the parameters.
* **`CarriedPieces`**, **`CarriedPieces.exists_parametrices`**: finitely many pieces which cover the surface give the uniform left and right parametrix.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Topology Filter Set Function Polyfold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Fredholm

variable {P : Type*} [TopologicalSpace P] {p₀ : P} {m : ℕ}

/-! ## 1. The remainders -/

section Remainders

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {E F G : ScBanach}

/-- **The remainders which are allowed in a parametrix**: `A_p = S_p + ι K_p`, `‖S_p‖ → 0`, `S_{p₀} = 0`, and `K_p` bounded with values in the next level. -/
def Nearly (F : ScBanach) (m : ℕ) (A : P → V →L[ℝ] F m) (p₀ : P) : Prop :=
  ∃ (S : P → V →L[ℝ] F m) (K : P → V →L[ℝ] F (m + 1)), Tendsto (fun p => ‖S p‖) (𝓝 p₀) (𝓝 0) ∧ S p₀ = 0 ∧ BddNear K p₀ ∧
    ∀ᶠ p in 𝓝 p₀, ∀ x, A p x = S p x + F.incl m (K p x)

namespace Nearly

variable {A B : P → V →L[ℝ] F m}

theorem of_small (h : Tendsto (fun p => ‖A p‖) (𝓝 p₀) (𝓝 0)) (h0 : A p₀ = 0) : Nearly F m A p₀ :=
  ⟨A, fun _ => 0, h, h0, BddNear.const _, Eventually.of_forall fun _ x => by simp⟩

theorem of_raise {K : P → V →L[ℝ] F (m + 1)} (hK : BddNear K p₀) (h : ∀ᶠ p in 𝓝 p₀, ∀ x, A p x = F.incl m (K p x)) : Nearly F m A p₀ :=
  ⟨fun _ => 0, K, by simp, rfl, hK, h.mono fun p hp x => by simp [hp]⟩

theorem zero : Nearly F m (fun _ : P => (0 : V →L[ℝ] F m)) p₀ := of_small (by simp) rfl

theorem congr (h : Nearly F m A p₀) (hAB : ∀ᶠ p in 𝓝 p₀, ∀ x, B p x = A p x) : Nearly F m B p₀ := by
  obtain ⟨S, K, h1, h2, h3, h4⟩ := h
  exact ⟨S, K, h1, h2, h3, by filter_upwards [h4, hAB] with p h h' x using (h' x).trans (h x)⟩

theorem add (h : Nearly F m A p₀) (h' : Nearly F m B p₀) : Nearly F m (fun p => A p + B p) p₀ := by
  obtain ⟨S, K, h1, h2, h3, h4⟩ := h
  obtain ⟨S', K', h1', h2', h3', h4'⟩ := h'
  refine ⟨fun p => S p + S' p, fun p => K p + K' p, squeeze_zero (fun _ => norm_nonneg _) (fun p => norm_add_le _ _) (by simpa using h1.add h1'), by simp [h2, h2'],
    h3.add h3', ?_⟩
  filter_upwards [h4, h4'] with p e e' x
  simp only [_root_.add_apply, e, e', map_add]; abel

theorem neg (h : Nearly F m A p₀) : Nearly F m (fun p => -A p) p₀ := by
  obtain ⟨S, K, h1, h2, h3, h4⟩ := h
  refine ⟨fun p => -S p, fun p => -K p, by simpa using h1, by simp [h2], h3.neg, ?_⟩
  filter_upwards [h4] with p e x
  simp only [_root_.neg_apply, e, map_neg]; abel

theorem sub (h : Nearly F m A p₀) (h' : Nearly F m B p₀) : Nearly F m (fun p => A p - B p) p₀ :=
  (h.add h'.neg).congr (Eventually.of_forall fun p x => by simp [sub_eq_add_neg])

theorem sum {𝒩 : Type*} (s : Finset 𝒩) {A : 𝒩 → P → V →L[ℝ] F m} (h : ∀ n ∈ s, Nearly F m (A n) p₀) : Nearly F m (fun p => ∑ n ∈ s, A n p) p₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero.congr (Eventually.of_forall fun p x => by simp)
  | insert n s hn ih =>
    exact ((h n (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))).congr (Eventually.of_forall fun p x => by
      rw [Finset.sum_insert hn])

/-- Composition with a bounded family on the right. -/
theorem comp_right (h : Nearly F m A p₀) {B : P → W →L[ℝ] V} (hB : BddNear B p₀) : Nearly F m (fun p => (A p).comp (B p)) p₀ := by
  obtain ⟨S, K, h1, h2, h3, h4⟩ := h
  refine ⟨fun p => (S p).comp (B p), fun p => (K p).comp (B p), tendsto_small_comp h1 hB, by simp [h2], h3.comp hB, ?_⟩
  filter_upwards [h4] with p e x using e _

/-- Composition with a family on the left which is bounded on two levels. -/
theorem comp_left (h : Nearly F m A p₀) {N : P → F m →L[ℝ] G m} {N' : P → F (m + 1) →L[ℝ] G (m + 1)} (hN : BddNear N p₀) (hN' : BddNear N' p₀)
    (hi : ∀ᶠ p in 𝓝 p₀, ∀ y, G.incl m (N' p y) = N p (F.incl m y)) : Nearly G m (fun p => (N p).comp (A p)) p₀ := by
  obtain ⟨S, K, h1, h2, h3, h4⟩ := h
  refine ⟨fun p => (N p).comp (S p), fun p => (N' p).comp (K p), tendsto_comp_small hN h1, by simp [h2], hN'.comp h3, ?_⟩
  filter_upwards [h4, hi] with p e e' x
  simp only [ContinuousLinearMap.comp_apply, e, map_add, e']

/-- Composition with an sc-operator on the left. -/
theorem comp_op (h : Nearly F m A p₀) (N : ScOperator F G) : Nearly G m (fun p => (N m).comp (A p)) p₀ :=
  h.comp_left (N := fun _ => N m) (N' := fun _ => N (m + 1)) (BddNear.const _) (BddNear.const _) (Eventually.of_forall fun _ y => N.incl_comm m y)

/-- Change of the parameters. -/
theorem comap (h : Nearly F m A p₀) {P' : Type*} [TopologicalSpace P'] {g : P' → P} {q₀ : P'} (hg : Tendsto g (𝓝 q₀) (𝓝 p₀)) (h0 : g q₀ = p₀) :
    Nearly F m (fun q => A (g q)) q₀ := by
  obtain ⟨S, K, h1, h2, ⟨C, h3⟩, h4⟩ := h
  exact ⟨fun q => S (g q), fun q => K (g q), h1.comp hg, by simp [h0, h2], ⟨C, hg.eventually h3⟩, hg.eventually h4⟩

end Nearly

end Remainders

/-! ## 2. Local parametrices -/

namespace LocalPar

variable {E F E' F' : ScBanach} {T : P → ScOperator E F} {L : P → ScOperator E' F'}

/-- A local parametrix from remainders of the kind `Nearly`. -/
theorem of_nearly {c : P → E m →L[ℝ] E m} {c' : P → F m →L[ℝ] F m} {N : P → F m →L[ℝ] E m} {N' : P → F (m + 1) →L[ℝ] E (m + 1)} (hN : BddNear N p₀)
    (hN' : BddNear N' p₀) (hi : ∀ᶠ p in 𝓝 p₀, ∀ y, E.incl m (N' p y) = N p (F.incl m y)) (hl : Nearly E m (fun p => (N p).comp (T p m) - c p) p₀)
    (hr : Nearly F m (fun p => (T p m).comp (N p) - c' p) p₀) : Nonempty (LocalPar T p₀ m c c') := by
  obtain ⟨S, K, h1, h2, h3, h4⟩ := hl
  obtain ⟨S', K', h1', h2', h3', h4'⟩ := hr
  refine ⟨⟨N, N', K, K', S, S', hN, hN', h3, h3', h1, h1', h2, h2', hi, ?_, ?_⟩⟩
  · filter_upwards [h4] with p e x
    have := e x
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, sub_eq_iff_eq_add] at this
    rw [this]; abel
  · filter_upwards [h4'] with p e y
    have := e y
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, sub_eq_iff_eq_add] at this
    rw [this]; abel

theorem nearly_left {c : P → E m →L[ℝ] E m} {c' : P → F m →L[ℝ] F m} (H : LocalPar T p₀ m c c') : Nearly E m (fun p => (H.N p).comp (T p m) - c p) p₀ :=
  ⟨H.SL, H.K, H.small_SL, H.SL_self, H.bdd_K, H.left.mono fun p e x => by rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, e]; abel⟩

theorem nearly_right {c : P → E m →L[ℝ] E m} {c' : P → F m →L[ℝ] F m} (H : LocalPar T p₀ m c c') : Nearly F m (fun p => (T p m).comp (H.N p) - c' p) p₀ :=
  ⟨H.SR, H.R, H.small_SR, H.SR_self, H.bdd_R, H.right.mono fun p e x => by rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, e]; abel⟩

/-- **A local parametrix is carried from a piece to the surface**: `e N_p b`, if `b T_p = L_p a` and `T_p e = f L_p` up to small terms and terms which raise the
level. -/
theorem carry {c : P → E' m →L[ℝ] E' m} {c' : P → F' m →L[ℝ] F' m} (H : LocalPar L p₀ m c c') (a : ScOperator E E') (b : ScOperator F F') (e : ScOperator E' E)
    (f : ScOperator F' F) (h1 : Nearly F' m (fun p => (b m).comp (T p m) - (L p m).comp (a m)) p₀)
    (h2 : Nearly F m (fun p => (T p m).comp (e m) - (f m).comp (L p m)) p₀) :
    Nonempty (LocalPar T p₀ m (fun p => (e m).comp ((c p).comp (a m))) fun p => (f m).comp ((c' p).comp (b m))) := by
  refine of_nearly (N := fun p => (e m).comp ((H.N p).comp (b m))) (N' := fun p => (e (m + 1)).comp ((H.N' p).comp (b (m + 1))))
    ((BddNear.const _).comp (H.bdd_N.comp (BddNear.const _))) ((BddNear.const _).comp (H.bdd_N'.comp (BddNear.const _))) ?_ ?_ ?_
  · filter_upwards [H.incl_N] with p h y
    simp only [ContinuousLinearMap.comp_apply, e.incl_comm, h, b.incl_comm]
  · have k1 := (h1.comp_left H.bdd_N H.bdd_N' H.incl_N).comp_op e
    have k2 := (H.nearly_left.comp_right (BddNear.const (a m))).comp_op e
    refine (k1.add k2).congr (Eventually.of_forall fun p x => ?_)
    simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
  · have k1 := h2.comp_right (H.bdd_N.comp (BddNear.const (b m)))
    have k2 := (H.nearly_right.comp_right (BddNear.const (b m))).comp_op f
    refine (k1.add k2).congr (Eventually.of_forall fun p x => ?_)
    simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, map_sub]; abel

/-- **An sc-Fredholm operator has a parametrix on the whole surface.** -/
theorem whole {D : ScOperator E F} (hD : IsScFredholm D) (p₀ : P) (m : ℕ) :
    Nonempty (LocalPar (fun _ : P => D) p₀ m (fun _ => ContinuousLinearMap.id ℝ _) fun _ => ContinuousLinearMap.id ℝ _) := by
  obtain ⟨Q, hQ⟩ := exists_scParametrix hD
  obtain ⟨⟨K, h1⟩, R, h2⟩ := hQ m
  exact ⟨.fixed p₀ (Q m) (Q (m + 1)) K R (Q.incl_comm m) h1 h2⟩

/-- Change of the parameters. -/
theorem comap {c : P → E m →L[ℝ] E m} {c' : P → F m →L[ℝ] F m} (H : LocalPar T p₀ m c c') {P' : Type*} [TopologicalSpace P'] {g : P' → P} {q₀ : P'}
    (hg : Tendsto g (𝓝 q₀) (𝓝 p₀)) (h0 : g q₀ = p₀) : Nonempty (LocalPar (fun q => T (g q)) q₀ m (fun q => c (g q)) fun q => c' (g q)) := by
  obtain ⟨C, b1⟩ := H.bdd_N
  obtain ⟨C', b2⟩ := H.bdd_N'
  exact of_nearly (N := fun q => H.N (g q)) (N' := fun q => H.N' (g q)) ⟨C, hg.eventually b1⟩ ⟨C', hg.eventually b2⟩ (hg.eventually H.incl_N) (H.nearly_left.comap hg h0)
    (H.nearly_right.comap hg h0)

end LocalPar

/-! ## 3. Finitely many pieces -/

universe u

variable {E F : ScBanach}

/-- **Pieces which cover the surface**, for the family `T_p` near `p₀` on the level `m`: on each piece `n` a family `L_n` with a local parametrix, the restrictions `a_n`, `b_n`
and the extensions `e_n`, `f_n`, which compare `L_n` and `T`; and `∑ e_n c_n a_n = 1`, `∑ f_n c'_n b_n = 1`. -/
structure CarriedPieces (T : P → ScOperator E F) (p₀ : P) (m : ℕ) (𝒩 : Type*) [Fintype 𝒩] where
  X : 𝒩 → ScBanach
  Y : 𝒩 → ScBanach
  L : ∀ n, P → ScOperator (X n) (Y n)
  c : ∀ n, P → X n m →L[ℝ] X n m
  c' : ∀ n, P → Y n m →L[ℝ] Y n m
  par : ∀ n, LocalPar (L n) p₀ m (c n) (c' n)
  a : ∀ n, ScOperator E (X n)
  b : ∀ n, ScOperator F (Y n)
  e : ∀ n, ScOperator (X n) E
  f : ∀ n, ScOperator (Y n) F
  restr : ∀ n, Nearly (Y n) m (fun p => (b n m).comp (T p m) - (L n p m).comp (a n m)) p₀
  ext : ∀ n, Nearly F m (fun p => (T p m).comp (e n m) - (f n m).comp (L n p m)) p₀
  sum_E : ∀ᶠ p in 𝓝 p₀, ∀ x, ∑ n, e n m (c n p (a n m x)) = x
  sum_F : ∀ᶠ p in 𝓝 p₀, ∀ y, ∑ n, f n m (c' n p (b n m y)) = y

/-- **The uniform parametrices of the family** from the parametrices on the pieces. -/
theorem CarriedPieces.exists_parametrices {T : P → ScOperator E F} {𝒩 : Type*} [Fintype 𝒩] (H : CarriedPieces T p₀ m 𝒩) :
    Nonempty (LeftParametrixAt T p₀ m) ∧ Nonempty (RightParametrixAt T p₀ m) :=
  exists_parametrices_of_sum (fun n => ((H.par n).carry (H.a n) (H.b n) (H.e n) (H.f n) (H.restr n) (H.ext n)).some) H.sum_E H.sum_F

/-- **Example**: a single piece for a family which is sc-Fredholm at `p₀` and continuous there in the operator norm on every level. -/
theorem exists_carriedPieces {T : P → ScOperator E F} (h : IsScFredholm (T p₀)) (hT : Tendsto (fun p => ‖T p m - T p₀ m‖) (𝓝 p₀) (𝓝 0)) :
    Nonempty (CarriedPieces T p₀ m Unit) := by
  obtain ⟨H⟩ := LocalPar.whole h p₀ m
  have h1 : Nearly F m (fun p => T p m - T p₀ m) p₀ := .of_small hT (sub_self _)
  exact ⟨{ X := fun _ => E, Y := fun _ => F, L := fun _ _ => T p₀, c := fun _ _ => ContinuousLinearMap.id ℝ _, c' := fun _ _ => ContinuousLinearMap.id ℝ _
           par := fun _ => H, a := fun _ => ScOperator.id E, b := fun _ => ScOperator.id F, e := fun _ => ScOperator.id E, f := fun _ => ScOperator.id F
           restr := fun _ => h1.congr (Eventually.of_forall fun p x => rfl), ext := fun _ => h1.congr (Eventually.of_forall fun p x => rfl)
           sum_E := Eventually.of_forall fun p x => by simp; rfl, sum_F := Eventually.of_forall fun p x => by simp; rfl }⟩

end SFT.Fredholm
