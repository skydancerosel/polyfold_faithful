import SFT.OverField.BlockInvariance

/-!
# Classes without ends for words of some lengths

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.5.

A constant sphere with three marked points cannot be a part of a building with one marked sphere `c`, so it does not occur at the faces of the blocks. In `H(t)` its class gives a term of degree `3` in the variables `t_i`. The words of length `4` and more on constant spheres do occur at the faces. This file splits off the words of some lengths for classes without ends.

* `MarkedPieces.select p`: the integrals `c(x, w)` with `p x |w|`.
* `select_add`: `H(t)` is the sum of the series for `p` and for `¬ p`.
* **`isoOverCoeff_select`**: if the classes for `¬ p` have no ends, their series contains only `t_i`, `ħ` and `T`; it is in the centre in the graded sense, so that the differential and the homology do not change if it is left out.
* **`IsBlockData.isoOverCoeff_of_select`**: the homologies of the full `H₀(t)` and `H₁(t)` are isomorphic if the blocks satisfy `IsBlockData` for the series without these terms. The two terms which are split off need not be equal, and nothing is said about this.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function MarkedPieces
open scoped NNReal

variable {O τ : Type*} {V : Vars O} {K : ℝ≥0} [Finite τ] {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

namespace MarkedPieces

variable {X : Type*} (S : MarkedPieces V odd 𝕜 X)

open Classical in
/-- The integrals `c(x, w)` with `p x |w|`; the others are replaced by `0`. -/
def select (p : X → ℕ → Prop) : MarkedPieces V odd 𝕜 X where
  N := S.N
  P := S.P
  g := S.g
  A := S.A
  c x w := if p x w.length then S.c x w else 0
  swap x l i j l' := by
    have e : (l ++ i :: j :: l').length = (l ++ j :: i :: l').length := by simp
    rw [e]
    split_ifs
    · exact S.swap x l i j l'
    · rw [mul_zero]
  par x w h := S.par x w (ite_ne_right_iff.1 h).2
  bdd := S.bdd.imp fun _ hb x w h => hb x w (ite_ne_right_iff.1 h).2
  finite C := (S.finite C).subset fun _ ⟨w, h, h'⟩ => ⟨w, (ite_ne_right_iff.1 h).2, h'⟩

omit [Finite τ] in
theorem select_ne {p : X → ℕ → Prop} {x : X} {w : List τ} (h : (S.select p).c x w ≠ 0) : p x w.length ∧ S.c x w ≠ 0 := by
  classical exact ite_ne_right_iff.1 h

omit [Finite τ] in
theorem PeriodBound.select {S : MarkedPieces V odd 𝕜 X} (hS : S.PeriodBound K) (p : X → ℕ → Prop) : (S.select p).PeriodBound K := hS.imp fun _ hb x w h => hb x w (S.select_ne h).2

/-- **The series is the sum of the two parts.** -/
theorem select_add (hS : S.PeriodBound K) (p : X → ℕ → Prop) : (S.toFam hS).sum = ((S.select p).toFam (hS.select p)).sum + ((S.select fun x r => ¬ p x r).toFam (hS.select _)).sum := HatOver.ext fun m => by
  classical
  change (S.toFam hS).sum.1 m = ((S.select p).toFam (hS.select p)).sum.1 m + ((S.select fun x r => ¬ p x r).toFam (hS.select _)).sum.1 m
  have key : ∀ (p : X → ℕ → Prop) (i : X × (τ →₀ ℕ)), ((S.select p).toFam (hS.select p)).coef i * ((((S.select p).toFam (hS.select p)).term i).1.1 m : 𝕜) =
      if p i.1 (wd i.2).length then (S.toFam hS).coef i * (((S.toFam hS).term i).1.1 m : 𝕜) else 0 := fun p i => by
    split_ifs with h
    · have hc : ((S.select p).toFam (hS.select p)).c i.1 (wd i.2) = (S.toFam hS).c i.1 (wd i.2) := if_pos h
      have e1 : ((S.select p).toFam (hS.select p)).coef i = (S.toFam hS).coef i := by unfold MarkedFam.coef; rw [hc]; rfl
      have e2 : ((S.select p).toFam (hS.select p)).term i = (S.toFam hS).term i := by unfold MarkedFam.term; rw [hc]; rfl
      rw [e1, e2]
    · have hc : ((S.select p).toFam (hS.select p)).c i.1 (wd i.2) = 0 := if_neg h
      simp [MarkedFam.coef, hc]
  have hfin := ((S.toFam hS).locFin.fin m)
  have hf : ∀ p : X → ℕ → Prop, (support fun i : X × (τ →₀ ℕ) => if p i.1 (wd i.2).length then (S.toFam hS).coef i * (((S.toFam hS).term i).1.1 m : 𝕜) else 0).Finite := fun p =>
    hfin.subset fun i hi => Rat.cast_ne_zero.1 (right_ne_zero_of_mul (ite_ne_right_iff.1 hi).2)
  rw [MarkedFam.sum_apply, MarkedFam.sum_apply, MarkedFam.sum_apply, finsum_congr (key p), finsum_congr (key fun x r => ¬ p x r), ← finsum_add_distrib (hf p) (hf fun x r => ¬ p x r)]
  refine finsum_congr fun i => ?_
  by_cases h : p i.1 (wd i.2).length
  · rw [if_pos h, if_neg (fun h' => h' h), add_zero]
  · rw [if_neg h, if_pos h, zero_add]

variable {S} {p : X → ℕ → Prop}

/-- The series of classes without ends contains the variables `t_i`, `ħ` and `T` only. -/
theorem isCoeff_select (hS : S.PeriodBound K) (hE : ∀ x r, p x r → S.N x = [] ∧ S.P x = []) : IsCoeff (Set.range Sum.inr) ((S.select p).toFam (hS.select p)).sum := fun m hm => by
  obtain ⟨x, w, h1, rfl, -⟩ := MarkedFam.exists_of_sum_ne _ hm
  obtain ⟨h2, h3⟩ := hE x _ ((S.select_ne h1).1)
  have e : ((S.select p).toFam (hS.select p)).typ x w = withT ⟨0, 0, S.g x - 1, S.A x⟩ (cnt w) := by
    change withT ⟨cnt (S.N x), cnt (S.P x), _, _⟩ _ = _
    rw [h2, h3]; rfl
  rw [e]
  refine ⟨(Finsupp.mapDomain_zero : Finsupp.mapDomain Sum.inl (0 : O →₀ ℕ) = 0), ?_⟩
  rintro (o | i) ho
  · refine absurd ?_ ho
    change (Finsupp.mapDomain Sum.inl (0 : O →₀ ℕ) + (cnt w).mapDomain Sum.inr : O ⊕ τ →₀ ℕ) (Sum.inl o) = 0
    rw [Finsupp.mapDomain_zero, zero_add]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  · exact ⟨i, rfl⟩

variable (hS : S.PeriodBound K) (hg : ∀ x w, S.c x w ≠ 0 → 0 ≤ S.g x) (hb : S.Boundary) (hE : ∀ x r, ¬ p x r → S.N x = [] ∧ S.P x = [])

include hg in
theorem select_oGe (p : X → ℕ → Prop) : ((S.select p).toFam (hS.select p)).sum ∈ oGe 𝕜 ((V.withForms τ odd).dataHat K) (-1) :=
  MarkedFam.sum_mem_oGe _ fun x w h => by have := hg x w (S.select_ne h).2; change -1 ≤ S.g x - 1; omega

/-- The Hamiltonian without the integrals for `¬ p`, as a difference. -/
def subSelect : HbarHam (hbarPartOver 𝕜 (Set.range Sum.inr) (isWeylT V K odd)) :=
  (S.hbarHam hS hg hb).subCoeff _ (isCoeff_select hS hE) (((S.select fun x r => ¬ p x r).toFam (hS.select _)).grade_sum.trans (by rw [χ_one, Rat.cast_neg, Rat.cast_one, neg_one_smul])) (select_oGe hS hg _)

theorem subSelect_H : (subSelect hS hg hb hE).H = ((S.select p).toFam (hS.select p)).sum := by
  change (S.toFam hS).sum - ((S.select fun x r => ¬ p x r).toFam (hS.select _)).sum = _
  rw [S.select_add hS p, add_sub_cancel_right]

include hS hg hb hE in
/-- **The boundary identity holds without the integrals which are left out.** -/
theorem boundary_select : (S.select p).Boundary := by
  refine boundary_of_toFam_sq (hS.select p) ?_
  rw [← subSelect_H hS hg hb hE]
  exact (subSelect hS hg hb hE).sq

/-- **Integrals over classes without ends can be left out of `H(t)`**, for words of some lengths only: the homology does not change. -/
theorem isoOverCoeff_select : (S.hbarHam hS hg hb).IsoOverCoeff ((S.select p).hbarHam (hS.select p) (fun x w h => hg x w (S.select_ne h).2) (boundary_select hS hg hb hE)) := by
  have e : (S.select p).hbarHam (hS.select p) (fun x w h => hg x w (S.select_ne h).2) (boundary_select hS hg hb hE) = subSelect hS hg hb hE := by
    have h1 : ∀ h h' : HbarHam (hbarPartOver 𝕜 (Set.range Sum.inr) (isWeylT V K odd)), h.H = h'.H → h = h' := by
      rintro ⟨⟨H, _, _⟩, _⟩ ⟨⟨H', _, _⟩, _⟩ h
      change H = H' at h
      subst h; rfl
    exact h1 _ _ (subSelect_H hS hg hb hE).symm
  rw [e]
  exact HbarHam.subCoeff_iso _ _ _ _

end MarkedPieces

/-- **The invariance for the full Hamiltonians.** Let the classes for `¬ p₀` and `¬ p₁` have no ends, and let the blocks satisfy `IsBlockData` for the series of `H₀(t)` and `H₁(t)` without the integrals over these classes. Then the homologies of `[H₀(t), ·]` and `[H₁(t), ·]` are isomorphic as algebras over the series in `t_i`, `ħ` and `T`.
The terms which are left out contain only `t_i`, `ħ` and `T`, so that the graded commutators with the full series are the same. The terms for `H₀(t)` and `H₁(t)` are not compared. -/
theorem IsBlockData.isoOverCoeff_of_select {X₀ X₁ X Y : Type*} {S₀ : MarkedPieces V odd 𝕜 X₀} {S₁ : MarkedPieces V odd 𝕜 X₁} {hS₀ : S₀.PeriodBound K} {hS₁ : S₁.PeriodBound K} {p₀ : X₀ → ℕ → Prop} {p₁ : X₁ → ℕ → Prop}
    {F : MarkedFam V K odd 𝕜 0 X} {G : MarkedFam V K odd 𝕜 0 Y} {k : Y → ℕ} (D : IsBlockData (hS₀.select p₀) (hS₁.select p₁) F G k) (hE₀ : ∀ x r, ¬ p₀ x r → S₀.N x = [] ∧ S₀.P x = []) (hE₁ : ∀ x r, ¬ p₁ x r → S₁.N x = [] ∧ S₁.P x = [])
    (hg₀ : ∀ x w, S₀.c x w ≠ 0 → 0 ≤ S₀.g x) (hb₀ : S₀.Boundary) (hg₁ : ∀ x w, S₁.c x w ≠ 0 → 0 ≤ S₁.g x) (hb₁ : S₁.Boundary) : (S₀.hbarHam hS₀ hg₀ hb₀).IsoOverCoeff (S₁.hbarHam hS₁ hg₁ hb₁) :=
  (isoOverCoeff_select hS₀ hg₀ hb₀ hE₀).trans ((D.isoOverCoeff _ _ _ _).trans (isoOverCoeff_select hS₁ hg₁ hb₁ hE₁).symm)

end SFT.Weyl
