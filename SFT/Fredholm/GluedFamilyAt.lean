import SFT.Fredholm.OneNeighbourhood
import SFT.Fredholm.GluedFamily

/-!
# The operators of a surface near a parameter with glued necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 11.3 (stated there without proof); HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3 to §4.5
(Propositions 4.23 and 4.25).

`GluedFamily` treats the operators `D + ∑_n η'_n (L_n(p) - L_n(p₀)) ρ_n` near the parameter `p₀` without gluing. Here `q` is any parameter; some necks may be glued at `q`. The operator `D_q` on the surface
without gluing has the coefficients which belong to `q`, and on the neck `n` it is given by an operator `A_n` on pairs of maps, which also has the coefficients of `q` but no gluing. Near `q` the operators
are

`T_p = D_q + ∑_n η'_n (L_n(p) - A_n) ρ_n`.

* `Necks.opAt`: these operators; `Necks.op` is the case `A_n = L_n(p₀)`.
* `Necks.PatchAt`: what is needed on the level `m`: as `Necks.Patch`, where on the part of the necks away from the middle `L_n(p) - A_n` is a remainder at `q`.
* **`Necks.PatchAt.exists_parametrices`**: the parametrices of `T_p` near `q`.
* **`Necks.hasParametrices`**: the condition of `OneNeighbourhood` at `q`.
* `Necks.Patch.toAt`: the data at `p₀` are a special case, so the data exist.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Topology Filter Set Function Polyfold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Fredholm

variable {P : Type*} [TopologicalSpace P] {E F : ScBanach}

namespace Necks

variable {𝒩 : Type*} (H : Necks P E F 𝒩) (D : ScOperator E F) (A : ∀ n, ScOperator (H.X n) (H.Y n)) (q : P)

/-- The difference `L_n(p) - A_n`. -/
def difAt (n : 𝒩) (m : ℕ) (p : P) : H.X n m →L[ℝ] H.Y n m := H.L n p m - A n m

lemma incl_difAt (n : 𝒩) (m : ℕ) (p : P) (x : H.X n (m + 1)) : (H.Y n).incl m (H.difAt A n (m + 1) p x) = H.difAt A n m p ((H.X n).incl m x) := by
  simp only [difAt, _root_.sub_apply, map_sub, ScOperator.incl_comm]

variable [Fintype 𝒩]

/-- **The operators of the surface near `q`**, `T_p = D + ∑_n η'_n (L_n(p) - A_n) ρ_n`. -/
def opAt (p : P) : ScOperator E F where
  lvl m := D m + ∑ n, (H.η' n m).comp ((H.difAt A n m p).comp (H.ρ n m))
  incl_comm m x := by
    simp only [_root_.add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply, map_add, map_sum, ScOperator.incl_comm, incl_difAt]

lemma opAt_apply (m : ℕ) (p : P) (x : E m) : H.opAt D A p m x = D m x + ∑ n, H.η' n m (H.difAt A n m p (H.ρ n m x)) := by
  simp [opAt]

/-- The operators of `GluedFamily` are the case `A_n = L_n(p₀)`. -/
theorem opAt_eq_op (p₀ p : P) : H.opAt D (fun n => H.L n p₀) p = H.op D p₀ p := rfl

theorem strongly_opAt {m : ℕ} (h : ∀ n, StronglyContAt (fun p => H.L n p m) q) : StronglyContAt (fun p => H.opAt D A p m) q := by
  intro x
  simp only [opAt_apply]
  have h2 : Tendsto (fun q : P × E m => q.2) (𝓝 (q, x)) (𝓝 x) := continuous_snd.tendsto (q, x)
  refine Tendsto.add (((D m).continuous.tendsto x).comp h2) (tendsto_finsetSum _ fun n _ => ?_)
  have h1 : Tendsto (fun r : P × E m => (r.1, H.ρ n m r.2)) (𝓝 (q, x)) (𝓝 (q, H.ρ n m x)) :=
    (continuous_fst.prodMk ((H.ρ n m).continuous.comp continuous_snd)).tendsto (q, x)
  have h3 : Tendsto (fun r : P × E m => A n m (H.ρ n m r.2)) (𝓝 (q, x)) (𝓝 (A n m (H.ρ n m x))) :=
    (((A n m).comp (H.ρ n m)).continuous.tendsto x).comp h2
  exact ((H.η' n m).continuous.tendsto _).comp (((h n (H.ρ n m x)).comp h1).sub h3)

/-- **What is needed on the level `m` near `q`** to patch the parametrices of the necks and of the operator `D`. -/
structure PatchAt (m : ℕ) where
  /-- The cut-off operators of the necks. -/
  c : ∀ n, P → H.X n m →L[ℝ] H.X n m
  c' : ∀ n, P → H.Y n m →L[ℝ] H.Y n m
  par : ∀ n, LocalPar (H.L n) q m (c n) (c' n)
  /-- The cut-off operators of the core. -/
  χ : ScOperator E E
  χ' : ScOperator F F
  /-- The cut-off operators which are `1` where `χ`, `χ'` do not vanish. -/
  χt : ScOperator E E
  χt' : ScOperator F F
  read : ∀ n, Raises (H.Y n) m ((H.ρ' n m).comp (D m) - (A n m).comp (H.ρ n m))
  ext : ∀ n, Raises F m ((D m).comp (H.η n m) - (H.η' n m).comp (A n m))
  comm : Raises F m ((χ' m).comp (D m) - (D m).comp (χ m))
  commt : Raises F m ((D m).comp (χt m) - (χt' m).comp (D m))
  small_left : ∀ n, Nearly (H.Y n) m (fun p => ((H.ρ' n m).comp (H.η' n m) - ContinuousLinearMap.id ℝ _).comp (H.difAt A n m p)) q
  small_right : ∀ n, Nearly (H.Y n) m (fun p => (H.difAt A n m p).comp ((H.ρ n m).comp (H.η n m) - ContinuousLinearMap.id ℝ _)) q
  small_core : ∀ n, Nearly F m (fun p => ((χ' m).comp (H.η' n m)).comp (H.difAt A n m p)) q
  small_coret : ∀ n, Nearly (H.Y n) m (fun p => (H.difAt A n m p).comp ((H.ρ n m).comp (χt m))) q
  sum_E : ∀ᶠ p in 𝓝 q, ∀ x, χt m (χ m x) + ∑ n, H.η n m (c n p (H.ρ n m x)) = x
  sum_F : ∀ᶠ p in 𝓝 q, ∀ y, χt' m (χ' m y) + ∑ n, H.η' n m (c' n p (H.ρ' n m y)) = y

/-- The data at the parameter `p₀` without gluing are a special case. -/
def Patch.toAt {H : Necks P E F 𝒩} {D : ScOperator E F} {p₀ : P} {m : ℕ} (Q : H.Patch D p₀ m) : H.PatchAt D (fun n => H.L n p₀) p₀ m :=
  { c := Q.c, c' := Q.c', par := Q.par, χ := Q.χ, χ' := Q.χ', χt := Q.χt, χt' := Q.χt', read := Q.read, ext := Q.ext, comm := Q.comm, commt := Q.commt, small_left := Q.small_left
    small_right := Q.small_right, small_core := Q.small_core, small_coret := Q.small_coret, sum_E := Q.sum_E, sum_F := Q.sum_F }

namespace PatchAt

variable {H D A q} {m : ℕ} (Q : H.PatchAt D A q m)

include Q in
/-- **The parametrix on the core**, from a parametrix of `D`. -/
theorem core (hD : IsScFredholm D) : Nonempty (LocalPar (H.opAt D A) q m (fun _ => (Q.χt m).comp ((ContinuousLinearMap.id ℝ _).comp (Q.χ m)))
    fun _ => (Q.χt' m).comp ((ContinuousLinearMap.id ℝ _).comp (Q.χ' m))) := by
  obtain ⟨W⟩ := LocalPar.whole hD q m
  refine W.carry Q.χ Q.χ' Q.χt Q.χt' ?_ ?_
  · have h1 := Nearly.sum Finset.univ fun n _ => (Q.small_core n).comp_right (BddNear.const (H.ρ n m))
    refine ((Q.comm.nearly q).add h1).congr (Eventually.of_forall fun p x => ?_)
    simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply, opAt_apply, map_add, map_sum]; abel
  · have h1 := Nearly.sum Finset.univ fun n _ => (Q.small_coret n).comp_op (H.η' n)
    refine ((Q.commt.nearly q).add h1).congr (Eventually.of_forall fun p x => ?_)
    simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply, opAt_apply]; abel

/-- **The parametrix on the neck `n`.** -/
theorem neck (n : 𝒩) : Nonempty (LocalPar (H.opAt D A) q m (fun p => (H.η n m).comp ((Q.c n p).comp (H.ρ n m)))
    fun p => (H.η' n m).comp ((Q.c' n p).comp (H.ρ' n m))) := by
  classical
  refine (Q.par n).carry (H.ρ n) (H.ρ' n) (H.η n) (H.η' n) ?_ ?_
  · have h1 := (Q.small_left n).comp_right (BddNear.const (H.ρ n m))
    refine (((Q.read n).nearly q).add h1).congr (Eventually.of_forall fun p x => ?_)
    simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, opAt_apply, map_add, map_sum, ContinuousLinearMap.id_apply]
    rw [Finset.sum_eq_single n (fun k _ hk => H.disj' n k hk.symm m _) (fun h => absurd (Finset.mem_univ n) h)]
    simp only [difAt, _root_.sub_apply]; abel
  · have h1 := (Q.small_right n).comp_op (H.η' n)
    refine (((Q.ext n).nearly q).add h1).congr (Eventually.of_forall fun p x => ?_)
    simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, opAt_apply, ContinuousLinearMap.id_apply]
    rw [Finset.sum_eq_single n (fun k _ hk => by rw [H.disj k n hk m x, map_zero, map_zero]) (fun h => absurd (Finset.mem_univ n) h)]
    simp only [difAt, _root_.sub_apply, map_sub]; abel

include Q in
/-- **The parametrices of the operators of the surface near `q`**, all necks at once, whether they are glued at `q` or not. -/
theorem exists_parametrices (hD : IsScFredholm D) :
    Nonempty (LeftParametrixAt (H.opAt D A) q m) ∧ Nonempty (RightParametrixAt (H.opAt D A) q m) := by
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

end PatchAt

variable {H D A q}

/-- **The condition of `OneNeighbourhood` at `q`** for the operators of the surface. -/
theorem hasParametrices (hD : IsScFredholm D) (Q : ∀ m, Nonempty (H.PatchAt D A q m)) (hL : ∀ n m, StronglyContAt (fun p => H.L n p m) q) : HasParametrices (H.opAt D A) {q} where
  left := by rintro _ rfl m; exact ((Q m).some.exists_parametrices hD).1
  right := by rintro _ rfl m; exact ((Q m).some.exists_parametrices hD).2
  strongly := by rintro _ rfl m; exact H.strongly_opAt D A _ fun n => hL n m

end Necks

end SFT.Fredholm
