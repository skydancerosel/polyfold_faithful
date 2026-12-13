import GWMemoir.P1NCRgAbs

/-!
# Regularizing operators patched from finitely many models

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Proposition 1.1.10 of the book, in the form used for the operator along the centre
of a nodal chart on a tree of spheres: an sc-operator `T : E → F`, an sc-operator `ι : E → Ē`
reflecting the levels, and two finite families of regularizing models
`T₁ᵢ : E₁ᵢ → F₁ᵢ` (the components) and `T₂ⱼ : E₂ⱼ → F₂ⱼ` (the nodes) with sc-operators
`R : E → Eᵢ`, `S : Eᵢ → Ē` such that `Σᵢ S₁ᵢ R₁ᵢ + Σⱼ S₂ⱼ R₂ⱼ = ι`.

## Main results

* **`nt_regularizing_fin_loc`**: if the local statements `P1NCRLoc T (Tᵢ Rᵢ)` hold for all models,
  `T` is regularizing; `nt_regularizing_fin_loc_iff`: the converse;
* **`nt_regularizing_fin`**: the same from level-raising remainders `Tᵢ Rᵢ − Qᵢ T`
  (`GWMemoir.P1NCRRaise`).

These generalize `GWMemoir.p1ncr_regularizing_amb_loc` and `GWMemoir.p1ncr_regularizing_amb`
from two models to finitely many.
-/

set_option linter.unusedSectionVars false

open Set Function
open Polyfold

noncomputable section

namespace GWMemoir

variable {E F Eb : ScBanach} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E₁ F₁ : ι → ScBanach} {E₂ F₂ : κ → ScBanach}

/-- **Patching regularizing sc-operators from finitely many models, from the local
statements**: let `ι' : E → Ē` reflect the levels and `Σᵢ S₁ᵢ R₁ᵢ + Σⱼ S₂ⱼ R₂ⱼ = ι'`.  If all
models are regularizing and the local statements hold for all `T₁ᵢ R₁ᵢ` and `T₂ⱼ R₂ⱼ`, then `T`
is regularizing. -/
theorem nt_regularizing_fin_loc {T : ScOperator E F} {T₁ : ∀ i, ScOperator (E₁ i) (F₁ i)}
    {T₂ : ∀ j, ScOperator (E₂ j) (F₂ j)} (h₁ : ∀ i, (T₁ i).IsRegularizing)
    (h₂ : ∀ j, (T₂ j).IsRegularizing) (ι' : ScOperator E Eb)
    (hι : ∀ (m : ℕ) (x : E 0), ι' 0 x ∈ range (Eb.toBase m) → x ∈ range (E.toBase m))
    (R₁ : ∀ i, ScOperator E (E₁ i)) (S₁ : ∀ i, ScOperator (E₁ i) Eb)
    (R₂ : ∀ j, ScOperator E (E₂ j)) (S₂ : ∀ j, ScOperator (E₂ j) Eb)
    (hS : ∀ x : E 0, (∑ i, S₁ i 0 (R₁ i 0 x)) + ∑ j, S₂ j 0 (R₂ j 0 x) = ι' 0 x)
    (hL₁ : ∀ i, P1NCRLoc T ((T₁ i).comp (R₁ i))) (hL₂ : ∀ j, P1NCRLoc T ((T₂ j).comp (R₂ j))) :
    T.IsRegularizing := by
  intro m
  induction m with
  | zero => intro e _; exact ⟨e, rfl⟩
  | succ m ih =>
    intro e he
    have hem : e ∈ range (E.toBase m) := ih e (F.range_toBase_succ_le m he)
    choose y₁ hy₁ using fun i => h₁ i (m + 1) _ (hL₁ i m e hem he)
    choose y₂ hy₂ using fun j => h₂ j (m + 1) _ (hL₂ j m e hem he)
    refine hι (m + 1) e ⟨(∑ i, S₁ i (m + 1) (y₁ i)) + ∑ j, S₂ j (m + 1) (y₂ j), ?_⟩
    rw [map_add, map_sum, map_sum]
    simp only [ScOperator.toBase_comm]
    rw [← hS e]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [hy₁ i]; rfl
    · exact Finset.sum_congr rfl fun j _ => by rw [hy₂ j]; rfl

/-- **The local statements are necessary and sufficient**: under the hypotheses of
`nt_regularizing_fin_loc`, `T` is regularizing if and only if the local statements hold for
all models. -/
theorem nt_regularizing_fin_loc_iff {T : ScOperator E F} {T₁ : ∀ i, ScOperator (E₁ i) (F₁ i)}
    {T₂ : ∀ j, ScOperator (E₂ j) (F₂ j)} (h₁ : ∀ i, (T₁ i).IsRegularizing)
    (h₂ : ∀ j, (T₂ j).IsRegularizing) (ι' : ScOperator E Eb)
    (hι : ∀ (m : ℕ) (x : E 0), ι' 0 x ∈ range (Eb.toBase m) → x ∈ range (E.toBase m))
    (R₁ : ∀ i, ScOperator E (E₁ i)) (S₁ : ∀ i, ScOperator (E₁ i) Eb)
    (R₂ : ∀ j, ScOperator E (E₂ j)) (S₂ : ∀ j, ScOperator (E₂ j) Eb)
    (hS : ∀ x : E 0, (∑ i, S₁ i 0 (R₁ i 0 x)) + ∑ j, S₂ j 0 (R₂ j 0 x) = ι' 0 x) :
    ((∀ i, P1NCRLoc T ((T₁ i).comp (R₁ i))) ∧ ∀ j, P1NCRLoc T ((T₂ j).comp (R₂ j))) ↔
      T.IsRegularizing :=
  ⟨fun h => nt_regularizing_fin_loc h₁ h₂ ι' hι R₁ S₁ R₂ S₂ hS h.1 h.2,
    fun h => ⟨fun _ => p1ncr_loc_of_regularizing h _, fun _ => p1ncr_loc_of_regularizing h _⟩⟩

/-- **Patching regularizing sc-operators from finitely many models, with the remainders**: as
`nt_regularizing_fin_loc`, with level-raising remainders `T₁ᵢ R₁ᵢ − Q₁ᵢ T` and
`T₂ⱼ R₂ⱼ − Q₂ⱼ T`. -/
theorem nt_regularizing_fin {T : ScOperator E F} {T₁ : ∀ i, ScOperator (E₁ i) (F₁ i)}
    {T₂ : ∀ j, ScOperator (E₂ j) (F₂ j)} (h₁ : ∀ i, (T₁ i).IsRegularizing)
    (h₂ : ∀ j, (T₂ j).IsRegularizing) (ι' : ScOperator E Eb)
    (hι : ∀ (m : ℕ) (x : E 0), ι' 0 x ∈ range (Eb.toBase m) → x ∈ range (E.toBase m))
    (R₁ : ∀ i, ScOperator E (E₁ i)) (S₁ : ∀ i, ScOperator (E₁ i) Eb)
    (R₂ : ∀ j, ScOperator E (E₂ j)) (S₂ : ∀ j, ScOperator (E₂ j) Eb)
    (Q₁ : ∀ i, ScOperator F (F₁ i)) (Q₂ : ∀ j, ScOperator F (F₂ j))
    (hS : ∀ x : E 0, (∑ i, S₁ i 0 (R₁ i 0 x)) + ∑ j, S₂ j 0 (R₂ j 0 x) = ι' 0 x)
    (hC₁ : ∀ i, P1NCRRaise (p1ncrSub ((T₁ i).comp (R₁ i)) ((Q₁ i).comp T)))
    (hC₂ : ∀ j, P1NCRRaise (p1ncrSub ((T₂ j).comp (R₂ j)) ((Q₂ j).comp T))) :
    T.IsRegularizing :=
  nt_regularizing_fin_loc h₁ h₂ ι' hι R₁ S₁ R₂ S₂ hS (fun i => p1ncr_loc_of_raise (hC₁ i))
    fun j => p1ncr_loc_of_raise (hC₂ j)

end GWMemoir
