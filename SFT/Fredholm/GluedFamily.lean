import SFT.Fredholm.CarriedParametrix

/-!
# The operators over the gluing parameters, all necks at once

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 11.3 (stated there without proof); HWZ, *Applications of Polyfold Theory I*, Memoirs
AMS 248, no. 1179, Propositions 4.8, 4.23, 4.25 (nodes).

`D : E → F` is the operator of the surface with all its nodes and interfaces, without gluing. Every neck `n` has a family `L_n(p)` between spaces of pairs of maps on two
half-cylinders, over a space `P` of parameters (all gluing parameters and the parameters `v` of the data); `L_n(p₀)` is the operator without gluing. With restrictions
`ρ_n`, `ρ'_n` to the ends and extensions `η_n`, `η'_n` by a cut-off function the operators of the surface are

`T_p = D + ∑_n η'_n (L_n(p) - L_n(p₀)) ρ_n`.

No gluing parameter is excluded: some of them, or all, may be `0`.

* `Raises`: an operator with values in the next level, for example the commutator of `D` with a cut-off function.
* **`Necks`**: these data; **`Necks.op`**: the family `T_p`; `op_self`: `T_{p₀} = D`; `strongly`: it is strongly continuous at `p₀` if the `L_n` are.
* **`Necks.Patch m`**: what is needed on the level `m`: local parametrices of the `L_n`, cut-off operators for the necks and for the core, and that `L_n(p) - L_n(p₀)` is
  small where the cut-off function of `η_n` is not `1` and on the core. The cut-off operators may depend on `m`.
* **`Necks.Patch.exists_parametrices`**: the uniform left and right parametrix of `T_p`; about `D` only `IsScFredholm D` is used.
* **`Necks.exists_uniform_inverse`**: with `E = ker D ⊕ X`, `F = C ⊕ im D`, the operators `(x, c) ↦ T_p x + c` are isomorphisms `X_m ⊕ C → F_m` for `p` near `p₀`, with
  uniform bounds for them and their inverses; `Necks.fredholmIndex_eventually_eq`: the index is that of `D`.
* `Necks.exists_example`: the data exist, with a neck, for a family which is continuous in the operator norm.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Topology Filter Set Function Polyfold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Fredholm

variable {P : Type*} [TopologicalSpace P]

/-- **An operator with values in the next level.** -/
def Raises {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : ScBanach) (m : ℕ) (A : V →L[ℝ] F m) : Prop :=
  ∃ K : V →L[ℝ] F (m + 1), ∀ x, A x = F.incl m (K x)

theorem Raises.nearly {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ScBanach} {m : ℕ} {A : V →L[ℝ] F m} (h : Raises F m A) (p₀ : P) :
    Nearly F m (fun _ : P => A) p₀ := by
  obtain ⟨K, hK⟩ := h
  exact .of_raise (BddNear.const K) (Eventually.of_forall fun _ => hK)

variable {E F : ScBanach}

/-- **The necks of a surface**: the families `L_n` on the pairs of ends, the restrictions `ρ_n`, `ρ'_n` and the extensions `η_n`, `η'_n`; different necks are disjoint. -/
structure Necks (P : Type*) (E F : ScBanach) (𝒩 : Type*) where
  X : 𝒩 → ScBanach
  Y : 𝒩 → ScBanach
  L : ∀ n, P → ScOperator (X n) (Y n)
  ρ : ∀ n, ScOperator E (X n)
  ρ' : ∀ n, ScOperator F (Y n)
  η : ∀ n, ScOperator (X n) E
  η' : ∀ n, ScOperator (Y n) F
  disj : ∀ n k, n ≠ k → ∀ m x, ρ n m (η k m x) = 0
  disj' : ∀ n k, n ≠ k → ∀ m y, ρ' n m (η' k m y) = 0

namespace Necks

variable {𝒩 : Type*} (H : Necks P E F 𝒩) (D : ScOperator E F) (p₀ : P)

/-- The change of the operator on the neck `n`. -/
def dif (n : 𝒩) (m : ℕ) (p : P) : H.X n m →L[ℝ] H.Y n m := H.L n p m - H.L n p₀ m

@[simp] lemma dif_self (n : 𝒩) (m : ℕ) : H.dif p₀ n m p₀ = 0 := sub_self _

lemma incl_dif (n : 𝒩) (m : ℕ) (p : P) (x : H.X n (m + 1)) : (H.Y n).incl m (H.dif p₀ n (m + 1) p x) = H.dif p₀ n m p ((H.X n).incl m x) := by
  simp only [dif, _root_.sub_apply, map_sub, ScOperator.incl_comm]

variable [Fintype 𝒩]

/-- **The operators of the surface**, `T_p = D + ∑_n η'_n (L_n(p) - L_n(p₀)) ρ_n`. -/
def op (p : P) : ScOperator E F where
  lvl m := D m + ∑ n, (H.η' n m).comp ((H.dif p₀ n m p).comp (H.ρ n m))
  incl_comm m x := by
    simp only [_root_.add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply, map_add, map_sum, ScOperator.incl_comm, incl_dif]

lemma op_eq (m : ℕ) (p : P) : H.op D p₀ p m = D m + ∑ n, (H.η' n m).comp ((H.dif p₀ n m p).comp (H.ρ n m)) := rfl

lemma op_apply (m : ℕ) (p : P) (x : E m) : H.op D p₀ p m x = D m x + ∑ n, H.η' n m (H.dif p₀ n m p (H.ρ n m x)) := by
  simp [op_eq]

/-- **Without gluing it is the operator `D`.** -/
@[simp] theorem op_self : H.op D p₀ p₀ = D := ScOperator.ext_base (by ext x; simp [op_apply])

theorem strongly {m : ℕ} (h : ∀ n, StronglyContAt (fun p => H.L n p m) p₀) : StronglyContAt (fun p => H.op D p₀ p m) p₀ := by
  intro x
  simp only [op_apply]
  have h2 : Tendsto (fun q : P × E m => q.2) (𝓝 (p₀, x)) (𝓝 x) := continuous_snd.tendsto (p₀, x)
  refine Tendsto.add (((D m).continuous.tendsto x).comp h2) (tendsto_finsetSum _ fun n _ => ?_)
  have h1 : Tendsto (fun q : P × E m => (q.1, H.ρ n m q.2)) (𝓝 (p₀, x)) (𝓝 (p₀, H.ρ n m x)) :=
    (continuous_fst.prodMk ((H.ρ n m).continuous.comp continuous_snd)).tendsto (p₀, x)
  have h3 : Tendsto (fun q : P × E m => H.L n p₀ m (H.ρ n m q.2)) (𝓝 (p₀, x)) (𝓝 (H.L n p₀ m (H.ρ n m x))) :=
    (((H.L n p₀ m).comp (H.ρ n m)).continuous.tendsto x).comp h2
  exact ((H.η' n m).continuous.tendsto _).comp (((h n (H.ρ n m x)).comp h1).sub h3)

/-- **What is needed on the level `m`** to patch the parametrices of the necks and of the operator `D`. -/
structure Patch (m : ℕ) where
  /-- The cut-off operators of the necks. -/
  c : ∀ n, P → H.X n m →L[ℝ] H.X n m
  c' : ∀ n, P → H.Y n m →L[ℝ] H.Y n m
  par : ∀ n, LocalPar (H.L n) p₀ m (c n) (c' n)
  /-- The cut-off operators of the core. -/
  χ : ScOperator E E
  χ' : ScOperator F F
  /-- The cut-off operators which are `1` where `χ`, `χ'` do not vanish. -/
  χt : ScOperator E E
  χt' : ScOperator F F
  read : ∀ n, Raises (H.Y n) m ((H.ρ' n m).comp (D m) - (H.L n p₀ m).comp (H.ρ n m))
  ext : ∀ n, Raises F m ((D m).comp (H.η n m) - (H.η' n m).comp (H.L n p₀ m))
  comm : Raises F m ((χ' m).comp (D m) - (D m).comp (χ m))
  commt : Raises F m ((D m).comp (χt m) - (χt' m).comp (D m))
  small_left : ∀ n, Nearly (H.Y n) m (fun p => ((H.ρ' n m).comp (H.η' n m) - ContinuousLinearMap.id ℝ _).comp (H.dif p₀ n m p)) p₀
  small_right : ∀ n, Nearly (H.Y n) m (fun p => (H.dif p₀ n m p).comp ((H.ρ n m).comp (H.η n m) - ContinuousLinearMap.id ℝ _)) p₀
  small_core : ∀ n, Nearly F m (fun p => ((χ' m).comp (H.η' n m)).comp (H.dif p₀ n m p)) p₀
  small_coret : ∀ n, Nearly (H.Y n) m (fun p => (H.dif p₀ n m p).comp ((H.ρ n m).comp (χt m))) p₀
  sum_E : ∀ᶠ p in 𝓝 p₀, ∀ x, χt m (χ m x) + ∑ n, H.η n m (c n p (H.ρ n m x)) = x
  sum_F : ∀ᶠ p in 𝓝 p₀, ∀ y, χt' m (χ' m y) + ∑ n, H.η' n m (c' n p (H.ρ' n m y)) = y

namespace Patch

variable {H D p₀} {m : ℕ} (Q : H.Patch D p₀ m)

include Q in
/-- **The parametrix on the core**, from a parametrix of `D`. -/
theorem core (hD : IsScFredholm D) : Nonempty (LocalPar (H.op D p₀) p₀ m (fun _ => (Q.χt m).comp ((ContinuousLinearMap.id ℝ _).comp (Q.χ m)))
    fun _ => (Q.χt' m).comp ((ContinuousLinearMap.id ℝ _).comp (Q.χ' m))) := by
  obtain ⟨W⟩ := LocalPar.whole hD p₀ m
  refine W.carry Q.χ Q.χ' Q.χt Q.χt' ?_ ?_
  · have h1 := Nearly.sum Finset.univ fun n _ => (Q.small_core n).comp_right (BddNear.const (H.ρ n m))
    refine ((Q.comm.nearly p₀).add h1).congr (Eventually.of_forall fun p x => ?_)
    simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply, op_apply, map_add, map_sum]; abel
  · have h1 := Nearly.sum Finset.univ fun n _ => (Q.small_coret n).comp_op (H.η' n)
    refine ((Q.commt.nearly p₀).add h1).congr (Eventually.of_forall fun p x => ?_)
    simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply, op_apply]; abel

/-- **The parametrix on the neck `n`.** -/
theorem neck (n : 𝒩) : Nonempty (LocalPar (H.op D p₀) p₀ m (fun p => (H.η n m).comp ((Q.c n p).comp (H.ρ n m)))
    fun p => (H.η' n m).comp ((Q.c' n p).comp (H.ρ' n m))) := by
  classical
  refine (Q.par n).carry (H.ρ n) (H.ρ' n) (H.η n) (H.η' n) ?_ ?_
  · have h1 := (Q.small_left n).comp_right (BddNear.const (H.ρ n m))
    refine (((Q.read n).nearly p₀).add h1).congr (Eventually.of_forall fun p x => ?_)
    simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, op_apply, map_add, map_sum, ContinuousLinearMap.id_apply]
    rw [Finset.sum_eq_single n (fun k _ hk => H.disj' n k hk.symm m _) (fun h => absurd (Finset.mem_univ n) h)]
    simp only [dif, _root_.sub_apply]; abel
  · have h1 := (Q.small_right n).comp_op (H.η' n)
    refine (((Q.ext n).nearly p₀).add h1).congr (Eventually.of_forall fun p x => ?_)
    simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, op_apply, ContinuousLinearMap.id_apply]
    rw [Finset.sum_eq_single n (fun k _ hk => by rw [H.disj k n hk m x, map_zero, map_zero]) (fun h => absurd (Finset.mem_univ n) h)]
    simp only [dif, _root_.sub_apply, map_sub]; abel

include Q in
/-- **The uniform parametrices of the operators of the surface**, all necks at once, near and at the parameter without gluing. -/
theorem exists_parametrices (hD : IsScFredholm D) :
    Nonempty (LeftParametrixAt (H.op D p₀) p₀ m) ∧ Nonempty (RightParametrixAt (H.op D p₀) p₀ m) := by
  refine exists_parametrices_of_sum (𝒩 := Option 𝒩)
    (c := fun o p => o.elim ((Q.χt m).comp ((ContinuousLinearMap.id ℝ _).comp (Q.χ m))) fun n => (H.η n m).comp ((Q.c n p).comp (H.ρ n m)))
    (c' := fun o p => o.elim ((Q.χt' m).comp ((ContinuousLinearMap.id ℝ _).comp (Q.χ' m))) fun n => (H.η' n m).comp ((Q.c' n p).comp (H.ρ' n m)))
    (fun o => ?_) ?_ ?_
  · cases o with
    | none => exact (Q.core hD).some
    | some n => exact (Q.neck n).some
  · filter_upwards [Q.sum_E] with p hp x
    rw [Fintype.sum_option]; exact hp x
  · filter_upwards [Q.sum_F] with p hp y
    rw [Fintype.sum_option]; exact hp y

end Patch

variable {H D p₀}

/-- **Uniform inverses for the operators of the surface.** -/
theorem exists_uniform_inverse (s : ScFredholmSplitting D) {m : ℕ} (Q : H.Patch D p₀ m) (hL : ∀ n, StronglyContAt (fun p => H.L n p m) p₀) :
    ∃ B, 0 < B ∧ ∀ᶠ p in 𝓝 p₀, ∃ e : (E.levelSub s.X m × F.levelSub s.C m) ≃L[ℝ] F m,
      (∀ q, e q = H.op D p₀ p m q.1 + q.2) ∧ ‖e.toContinuousLinearMap‖ ≤ B ∧ ‖e.symm.toContinuousLinearMap‖ ≤ B := by
  obtain ⟨⟨L⟩, ⟨R⟩⟩ := Q.exists_parametrices ⟨s⟩
  have hs : H.op D p₀ p₀ = D := H.op_self D p₀
  have key : ∀ (D' : ScOperator E F) (_ : D' = D), ∃ s' : ScFredholmSplitting D', s'.X = s.X ∧ s'.C = s.C := by
    rintro _ rfl; exact ⟨s, rfl, rfl⟩
  obtain ⟨s', h1, h2⟩ := key _ hs
  rw [← h1, ← h2]
  exact General.exists_uniform_inverse s' L R (H.strongly D p₀ hL)

/-- **The index of the operators of the surface is that of `D`.** -/
theorem fredholmIndex_eventually_eq (hD : IsScFredholm D) {m : ℕ} (Q : H.Patch D p₀ m) (hL : ∀ n, StronglyContAt (fun p => H.L n p m) p₀) :
    ∀ᶠ p in 𝓝 p₀, (H.op D p₀ p m).IsFredholm ∧ fredholmIndex (H.op D p₀ p m) = fredholmIndex (D m) := by
  obtain ⟨⟨L⟩, ⟨R⟩⟩ := Q.exists_parametrices hD
  have hs : H.op D p₀ p₀ = D := H.op_self D p₀
  obtain ⟨s'⟩ : IsScFredholm (H.op D p₀ p₀) := by rw [hs]; exact hD
  have h := General.fredholmIndex_eventually_eq s' L R (H.strongly D p₀ hL)
  rwa [hs] at h

/-- **The data exist**, with one neck, for a family of operators which is sc-Fredholm at `p₀` and continuous there in the operator norm on the level `m`. -/
theorem exists_example (T : P → ScOperator E F) (p₀ : P) (h : IsScFredholm (T p₀)) (m : ℕ) (hT : Tendsto (fun p => ‖T p m - T p₀ m‖) (𝓝 p₀) (𝓝 0)) :
    ∃ H : Necks P E F Unit, (∀ p, H.op (T p₀) p₀ p m = T p m) ∧ Nonempty (H.Patch (T p₀) p₀ m) := by
  obtain ⟨W⟩ := LocalPar.whole h p₀ m
  have h1 : Nearly F m (fun p => T p m - T p₀ m) p₀ := .of_small hT (sub_self _)
  obtain ⟨W'⟩ := W.carry (T := T) (ScOperator.id E) (ScOperator.id F) (ScOperator.id E) (ScOperator.id F)
    (h1.congr (Eventually.of_forall fun p x => rfl)) (h1.congr (Eventually.of_forall fun p x => rfl))
  let H : Necks P E F Unit :=
    { X := fun _ => E, Y := fun _ => F, L := fun _ => T, ρ := fun _ => ScOperator.id E, ρ' := fun _ => ScOperator.id F, η := fun _ => ScOperator.id E
      η' := fun _ => ScOperator.id F, disj := fun n k h => absurd (Subsingleton.elim n k) h, disj' := fun n k h => absurd (Subsingleton.elim n k) h }
  let zE : ScOperator E E := ⟨fun _ => 0, fun _ _ => by simp⟩
  let zF : ScOperator F F := ⟨fun _ => 0, fun _ _ => by simp⟩
  have z1 : ∀ x, zE m x = 0 := fun _ => rfl
  have z2 : ∀ x, zF m x = 0 := fun _ => rfl
  have i1 : ∀ x, ScOperator.id E m x = x := fun _ => rfl
  have i2 : ∀ x, ScOperator.id F m x = x := fun _ => rfl
  have n0 : ∀ {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : V →L[ℝ] F m}, (∀ x, A x = 0) → Raises F m A := fun h => ⟨0, fun x => by simp [h x]⟩
  have n1 : ∀ {A : P → E m →L[ℝ] F m}, (∀ p x, A p x = 0) → Nearly F m A p₀ := fun h => Nearly.zero.congr (Eventually.of_forall fun p x => by simp [h p x])
  refine ⟨H, fun p => ?_, ⟨{ c := fun _ => _, c' := fun _ => _, par := fun _ => W', χ := zE, χ' := zF, χt := zE, χt' := zF
                             read := fun _ => n0 fun x => ?_, ext := fun _ => n0 fun x => ?_, comm := n0 fun x => ?_, commt := n0 fun x => ?_
                             small_left := fun _ => n1 fun p x => ?_, small_right := fun _ => n1 fun p x => ?_, small_core := fun _ => n1 fun p x => ?_
                             small_coret := fun _ => n1 fun p x => ?_
                             sum_E := Eventually.of_forall fun p x => ?_, sum_F := Eventually.of_forall fun p x => ?_ }⟩⟩
  · ext x
    simp [op_apply, H, dif, i1, i2]
  all_goals simp [H, z1, z2, i1, i2]

end Necks

end SFT.Fredholm
