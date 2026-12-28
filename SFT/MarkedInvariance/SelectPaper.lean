import SFT.MarkedInvariance.SelectLengths

/-!
# Classes without ends on the algebra of the source

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.5.

The series of `WPOver V 𝕜 pol` in `ħ`, the letters `p` and the variables `t_i` have polynomials in the letters `q` as coefficients, and, for `pol = True`, Laurent polynomials in `T`. This file states `SelectLengths` for this algebra.

* `MarkedPieces.admP_hbarHam`: the series of a family with the conditions on the periods lies in the algebra.
* `MarkedPieces.isoOverCoeff_select_WP`: classes without ends can be left out for words of some lengths.
* **`IsBlockData.isoOverCoeff_WP_of_select`**: the homologies of the full `H₀(t)` and `H₁(t)` on this algebra are isomorphic.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function MarkedPieces
open scoped NNReal

variable {O τ : Type*} {V : Vars O} {K : ℝ≥0} [Finite τ] {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {pol : Prop}

namespace MarkedPieces

variable {X : Type*} {S : MarkedPieces V odd 𝕜 X} {p : X → ℕ → Prop}

omit [Finite τ] in
theorem HasPeriods.select {hS : S.PeriodBound K} (h : (S.toFam hS).HasPeriods pol) (p : X → ℕ → Prop) : ((S.select p).toFam (hS.select p)).HasPeriods pol := fun x w hx => h x w (S.select_ne hx).2

omit [Finite τ] in
theorem IsElementary.select {hS : S.PeriodBound K} (h : (S.toFam hS).IsElementary) (p : X → ℕ → Prop) : ((S.select p).toFam (hS.select p)).IsElementary :=
  ⟨fun x w hx => h.area x w (S.select_ne hx).2, fun x w hx => h.period x w (S.select_ne hx).2, fun x w hx => h.stable x w (S.select_ne hx).2⟩

variable (hS : S.PeriodBound K) (hg : ∀ x w, S.c x w ≠ 0 → 0 ≤ S.g x) (hb : S.Boundary)

/-- The support of `H(t)` is admissible, if the periods of the classes satisfy `HasPeriods`. -/
theorem admP_hbarHam (h : (S.toFam hS).HasPeriods pol) : (V.withForms τ odd).AdmP pol (support (S.hbarHam hS hg hb).H.1) :=
  Weyl.HasPeriods.admP h.types (hbarHam S hS hg hb).H_mem_oGe fun _ hm => MarkedFam.mem_types_of_sum_ne _ hm

/-- **Integrals over classes without ends can be left out of `H(t)`** on the algebra of the source. -/
theorem isoOverCoeff_select_WP (hE : ∀ x r, ¬ p x r → S.N x = [] ∧ S.P x = []) (k : (V.withForms τ odd).AdmP pol (support (S.hbarHam hS hg hb).H.1))
    (k' : (V.withForms τ odd).AdmP pol (support ((S.select p).hbarHam (hS.select p) (fun x w h => hg x w (S.select_ne h).2) (boundary_select hS hg hb hE)).H.1)) :
    ((S.hbarHam hS hg hb).toPOver k).IsoOverCoeff (((S.select p).hbarHam (hS.select p) (fun x w h => hg x w (S.select_ne h).2) (boundary_select hS hg hb hE)).toPOver k') := by
  set h := (S.hbarHam hS hg hb).toPOver k with hh
  set h' := ((S.select p).hbarHam (hS.select p) (fun x w h => hg x w (S.select_ne h).2) (boundary_select hS hg hb hE)).toPOver k' with hh'
  have e : ∀ m, (h.H - h'.H).1 m = ((S.select fun x r => ¬ p x r).toFam (hS.select _)).sum.1 m := fun m => by
    change (S.toFam hS).sum.1 m - ((S.select p).toFam (hS.select p)).sum.1 m = _
    have h1 := congrArg (fun f => f.1 m) (S.select_add hS p)
    change (S.toFam hS).sum.1 m = ((S.select p).toFam (hS.select p)).sum.1 m + ((S.select fun x r => ¬ p x r).toFam (hS.select _)).sum.1 m at h1
    rw [h1, add_sub_cancel_left]
  have hz : IsCoeff (Set.range Sum.inr) (h.H - h'.H) := fun m hm => isCoeff_select hS hE m (by rw [← e m]; exact hm)
  have ho : oGrade (V.withForms τ odd) (h.H - h'.H) = -(h.H - h'.H) := by
    change (oParity 𝕜 (isWeyl_dataP (V.withForms τ odd) pol)).σ (h.H - h'.H) = _
    rw [map_sub, h.odd, h'.odd]; abel
  have hs := h.subCoeff_iso hz ho ((oGe 𝕜 _ (-1)).sub_mem h.H_mem_oGe h'.H_mem_oGe)
  have e2 : h.subCoeff (h.H - h'.H) hz ho ((oGe 𝕜 _ (-1)).sub_mem h.H_mem_oGe h'.H_mem_oGe) = h' := by
    have h1 : ∀ h h' : HbarHam (hbarPartOver 𝕜 (Set.range Sum.inr) (isWeyl_dataP (V.withForms τ odd) pol)), h.H = h'.H → h = h' := by
      rintro ⟨⟨H, _, _⟩, _⟩ ⟨⟨H', _, _⟩, _⟩ h
      change H = H' at h
      subst h; rfl
    exact h1 _ _ (sub_sub_cancel _ _)
  rwa [e2] at hs

end MarkedPieces

/-- **The invariance for the full Hamiltonians on the algebra of the source.** The classes for `¬ p₀` and `¬ p₁` have no ends, and the blocks satisfy `IsBlockData` for the series without the integrals over these classes. -/
theorem IsBlockData.isoOverCoeff_WP_of_select {X₀ X₁ X Y : Type*} {S₀ : MarkedPieces V odd 𝕜 X₀} {S₁ : MarkedPieces V odd 𝕜 X₁} {hS₀ : S₀.PeriodBound K} {hS₁ : S₁.PeriodBound K} {p₀ : X₀ → ℕ → Prop} {p₁ : X₁ → ℕ → Prop}
    {F : MarkedFam V K odd 𝕜 0 X} {G : MarkedFam V K odd 𝕜 0 Y} {k : Y → ℕ} (D : IsBlockData (hS₀.select p₀) (hS₁.select p₁) F G k) (hE₀ : ∀ x r, ¬ p₀ x r → S₀.N x = [] ∧ S₀.P x = []) (hE₁ : ∀ x r, ¬ p₁ x r → S₁.N x = [] ∧ S₁.P x = [])
    (hg₀ : ∀ x w, S₀.c x w ≠ 0 → 0 ≤ S₀.g x) (hb₀ : S₀.Boundary) (hg₁ : ∀ x w, S₁.c x w ≠ 0 → 0 ≤ S₁.g x) (hb₁ : S₁.Boundary)
    (e₀ : (S₀.toFam hS₀).IsElementary) (e₁ : (S₁.toFam hS₁).IsElementary) (q₀ : (S₀.toFam hS₀).HasPeriods pol) (q₁ : (S₁.toFam hS₁).HasPeriods pol) (q : F.HasPeriods pol) :
    ((S₀.hbarHam hS₀ hg₀ hb₀).toPOver (admP_hbarHam hS₀ hg₀ hb₀ q₀)).IsoOverCoeff ((S₁.hbarHam hS₁ hg₁ hb₁).toPOver (admP_hbarHam hS₁ hg₁ hb₁ q₁)) := by
  obtain ⟨k₀, k₁, r⟩ := D.isoOverCoeff_WP (fun x w h => hg₀ x w (S₀.select_ne h).2) (boundary_select hS₀ hg₀ hb₀ hE₀) (fun x w h => hg₁ x w (S₁.select_ne h).2) (boundary_select hS₁ hg₁ hb₁ hE₁)
    (MarkedPieces.IsElementary.select e₀ p₀) (MarkedPieces.IsElementary.select e₁ p₁) (MarkedPieces.HasPeriods.select q₀ p₀) (MarkedPieces.HasPeriods.select q₁ p₁) q
  exact (isoOverCoeff_select_WP hS₀ hg₀ hb₀ hE₀ _ k₀).trans (r.trans (isoOverCoeff_select_WP hS₁ hg₁ hb₁ hE₁ _ k₁).symm)

end SFT.Weyl
