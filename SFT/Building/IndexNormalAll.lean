import SFT.Building.IndexNormalTerm
import SFT.Building.IndexNormalFrame

/-!
# The loops at all punctures, exchanged one after the other

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

At every puncture `x` of the surface there is a frame `Φ_x` in which `2 (∂̄ + A)(∂_s)` is `∂_s + J_x ∂_t + S_x(t)` up to decaying terms. For a second family of loops `S'_x`, without eigenvalues of
`-J_x ∂_t - S'_x` between `-w_m(x)` and `0`, there is a term of order zero `A'` with these loops, equal to `A` off a neighbourhood of the punctures, and

  `ind (∂̄ + A') = ind (∂̄ + A) + Σ_x (μ(Φ_{S'_x - ε}) - μ(Φ_{S_x - ε}))`.

* `Fredholm.SmLoop.czE`: the number `μ(Φ_{S - ε})`; `czE_zero`: for the loop `0` it is `-dim_ℂ V`.
* `PunctureFrames`: the frames at the punctures. `IsAsymptotic.exists_punctureFrames`: they come from the asymptotic forms.
* `PunctureFrames.term`: `A` with the new loops at the punctures of a finite set.
* **`PunctureFrames.exists_exchange_all`**: the statement above.
* **`PunctureFrames.exists_normal`**: with all `S'_x = 0`: `ind (∂̄ + A) = ind (∂̄ + A') + Σ_x (μ(Φ_{S_x - ε}) + dim_ℂ V_x)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop shiftS_apply scalarLoop isFundamental_scalar cz_scalar_neg)
open SFT.Node (eq_zero_of_mem_specSet)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. The numbers at the ends -/

section Number

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open Classical in
/-- **The number `μ(Φ_{S - ε})`**, if `ε` is not an eigenvalue of the shifted operator, and `0` otherwise. -/
def czE (J : ComplexStr V) (S : SmLoop V) (ε : ℝ) : ℤ := if h : (S.shift (-ε)).Nd J then (S.shift (-ε)).cz h else 0

lemma czE_eq {J : ComplexStr V} {S : SmLoop V} {ε : ℝ} (h : (S.shift (-ε)).Nd J) : czE J S ε = (S.shift (-ε)).cz h := dif_pos h

/-- For the loop `0` the number is `-dim_ℂ V`. -/
theorem czE_zero (J : ComplexStr V) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * Real.pi) : czE J (Mdl.zeroLoop V) ε = -(J.cdim : ℤ) := by
  obtain ⟨hc, h1⟩ := cz_scalar_neg J hε hε'
  have e : (Mdl.zeroLoop V).shift (-ε) = scalarLoop V (-ε) := Subtype.ext (ContinuousMap.ext fun x => ContinuousLinearMap.ext fun v => by
    change (0 : V) - (- -ε) • v = (-ε) • v
    rw [neg_neg, zero_sub, neg_smul])
  have h2 := isFundamental_scalar J hc
  rw [← e] at h2
  have h3 : ((Mdl.zeroLoop V).shift (-ε)).Nd J := Fredholm.SmLoop.nd_of_arc h2
  rw [czE_eq h3, Fredholm.SmLoop.cz_eq h3 h2, h1]

end Number

namespace EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A A₁ : X.S → F →L[ℝ] E2 →L[ℝ] F}

/-! ## 2. Terms which agree near a point -/

lemma zoOf_congr {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {φ : OpenPartialHomeomorph X.S ℂ} {Λ : X.S → V →L[ℝ] F} {Λ' : X.S → F →L[ℝ] V} {y : X.S} (h : A y = A₁ y) :
    zoOf B A φ Λ Λ' y = zoOf B A₁ φ Λ Λ' y := by rw [zoOf, zoOf, h]

namespace Frame

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A)

/-- The asymptotic form depends only on the values of the term near `x`. -/
theorem rest_congr (hx : Φ.x ∈ W.pts) (h : ∀ᶠ y in 𝓝 Φ.x, A₁ y = A y) (k m : ℕ) :
    P1WiEnd k (W.w m Φ.x) fun p => zoOf B A₁ Φ.φ Φ.Λ Φ.Λ' (X.polar Φ.φ p) - Φ.S (p.2 : S¹) := by
  obtain ⟨s, hs⟩ := Φ.exists_ge h
  refine (Φ.rest hx k m).congr (s₁ := s) fun p hp => ?_
  have h1 : A₁ (X.polar Φ.φ p) = A (X.polar Φ.φ p) := (hs p hp).2.1
  rw [zoOf_congr h1.symm]

end Frame

/-- **Frames for terms which agree near the point.** -/
theorem HasFrame.congr {U : Set X.S} (h : HasFrame B A U) {x : X.S} (hx : x ∈ W.pts) (hU : x ∈ U) (hA : ∀ᶠ y in 𝓝 x, A₁ y = A y) : HasFrame B A₁ U := by
  obtain ⟨V, i1, i2, i3, Φ, rfl⟩ := h
  have e : x = Φ.x := Φ.pt x hU hx
  subst e
  exact ⟨V, i1, i2, i3, Φ.withEnd A₁ Φ.loop Φ.gap (Φ.rest_congr hx hA), rfl⟩

/-! ## 3. The frames at the punctures -/

variable (B A) in
/-- **Frames at all punctures.** -/
structure PunctureFrames where
  V : W.Γ → Type
  [i₁ : ∀ x, NormedAddCommGroup (V x)]
  [i₂ : ∀ x, InnerProductSpace ℝ (V x)]
  [i₃ : ∀ x, FiniteDimensional ℝ (V x)]
  Φ : ∀ x, B.Frame (V x) A
  at_x : ∀ x, (Φ x).x = x.1
  mem : ∀ x, (Φ x).x ∈ (Φ x).U

attribute [instance] PunctureFrames.i₁ PunctureFrames.i₂ PunctureFrames.i₃

/-- **The asymptotic forms give frames at the punctures**, with the same loops. -/
theorem IsAsymptotic.exists_punctureFrames (h : B.IsAsymptotic A) (hA : B.IsZeroOrder A) : Nonempty (B.PunctureFrames A) := by
  choose V i₁ i₂ i₃ Ψ using fun x : W.Γ => h.punct x.1 x.2
  choose Φ h1 h2 h3 h4 using fun x : W.Γ => (Ψ x).some.exists_frame hA (Or.inl x.2)
  exact ⟨⟨V, Φ, h1, h2⟩⟩

namespace PunctureFrames

variable (𝓕 : B.PunctureFrames A)

lemma mem_Γ (x : W.Γ) : (𝓕.Φ x).x ∈ W.Γ := by rw [𝓕.at_x]; exact x.2

/-- **Admissible loops**: no eigenvalue of `-J_x ∂_t - S'_x` between `-w_m(x)` and `0`. -/
def Adm (S' : ∀ x, SmLoop (𝓕.V x)) : Prop := ∀ x m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp (𝓕.Φ x).J₀ (S' x).1), μ ∉ Ioo (-W.w m (𝓕.Φ x).x) 0

/-- The loops `0` are admissible, since the weights are below `2π`. -/
theorem adm_zero : 𝓕.Adm fun x => Mdl.zeroLoop (𝓕.V x) := fun x m μ hμ h =>
  h.2.ne (eq_zero_of_mem_specSet hμ (by rw [abs_of_neg h.2]; linarith [h.1, W.lt m (𝓕.Φ x).x]))

/-- `A` with the loops `S'_x` for `x` in the finite set `s`. -/
def term (χ : ∀ x, W.Cut (𝓕.Φ x).U) (S' : ∀ x, SmLoop (𝓕.V x)) (s : Finset W.Γ) : X.S → F →L[ℝ] E2 →L[ℝ] F := A + ∑ x ∈ s, (𝓕.Φ x).exTerm (χ x).χ (S' x)

variable (χ : ∀ x, W.Cut (𝓕.Φ x).U) (S' : ∀ x, SmLoop (𝓕.V x))

lemma term_insert [DecidableEq W.Γ] {s : Finset W.Γ} {x : W.Γ} (hx : x ∉ s) : 𝓕.term χ S' (insert x s) = 𝓕.term χ S' s + (𝓕.Φ x).exTerm (χ x).χ (S' x) := by
  rw [term, term, Finset.sum_insert hx, add_assoc, add_comm ((𝓕.Φ x).exTerm (χ x).χ (S' x))]

theorem isZeroOrder_term (hA : B.IsZeroOrder A) (s : Finset W.Γ) : B.IsZeroOrder (𝓕.term χ S' s) := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [term, Finset.sum_empty, add_zero]
  | insert x s hx ih => rw [term_insert 𝓕 χ S' hx]; exact ih.add_exTerm (𝓕.Φ x) (𝓕.mem_Γ x) (χ x) (S' x)

/-- At another point with a weight the term at `x` vanishes. -/
lemma exTerm_near {x : W.Γ} {y : X.S} (hy : y ∈ W.pts) (hyx : y ≠ x.1) : ∀ᶠ z in 𝓝 y, (𝓕.Φ x).exTerm (χ x).χ (S' x) z = 0 :=
  (𝓕.Φ x).exTerm_near_zero (χ := χ x) (S' x) fun h => hyx (((𝓕.Φ x).pt y ((χ x).supp h) hy).trans (𝓕.at_x x))

lemma term_near {s : Finset W.Γ} {y : X.S} (hy : y ∈ W.pts) (hs : ∀ x ∈ s, y ≠ x.1) : ∀ᶠ z in 𝓝 y, 𝓕.term χ S' s z = A z := by
  filter_upwards [(Filter.eventually_all_finset s).2 fun x hx => 𝓕.exTerm_near χ S' hy (hs x hx)] with z hz
  rw [term, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero hz, add_zero]

/-- Outside the punctures of `s` the asymptotic form is the one of `A`. -/
theorem rest_term_notMem {s : Finset W.Γ} {x : W.Γ} (hx : x ∉ s) (k m : ℕ) :
    P1WiEnd k (W.w m (𝓕.Φ x).x) fun p => zoOf B (𝓕.term χ S' s) (𝓕.Φ x).φ (𝓕.Φ x).Λ (𝓕.Φ x).Λ' (X.polar (𝓕.Φ x).φ p) - (𝓕.Φ x).S (p.2 : S¹) :=
  (𝓕.Φ x).rest_congr (Or.inl (𝓕.mem_Γ x)) (𝓕.term_near χ S' (Or.inl (𝓕.mem_Γ x)) fun x' hx' h => hx (by
    rw [Subtype.ext ((𝓕.at_x x).symm.trans h)]; exact hx')) k m

/-- **At the punctures of `s` the loop is `S'_x`.** -/
theorem rest_term_mem (h1 : ∀ x, (χ x).χ (𝓕.Φ x).x = 1) {s : Finset W.Γ} {x : W.Γ} (hx : x ∈ s) (k m : ℕ) :
    P1WiEnd k (W.w m (𝓕.Φ x).x) fun p => zoOf B (𝓕.term χ S' s) (𝓕.Φ x).φ (𝓕.Φ x).Λ (𝓕.Φ x).Λ' (X.polar (𝓕.Φ x).φ p) - (S' x).1 (p.2 : S¹) := by
  classical
  rw [← Finset.insert_erase hx, term_insert 𝓕 χ S' (Finset.notMem_erase x s)]
  exact (𝓕.Φ x).rest_exTerm (Or.inl (𝓕.mem_Γ x)) (𝓕.mem x) (h1 x) (S' x) (𝓕.rest_term_notMem χ S' (Finset.notMem_erase x s)) k m

/-- **Frames at all points with weights** for the new term. -/
theorem hasFrame_term (h1 : ∀ x, (χ x).χ (𝓕.Φ x).x = 1) (hS : 𝓕.Adm S') (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (s : Finset W.Γ) :
    ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B (𝓕.term χ S' s) U := fun x hx => by
  by_cases h : ∃ x' ∈ s, x = x'.1
  · obtain ⟨x', hx', rfl⟩ := h
    exact ⟨(𝓕.Φ x').U, 𝓕.at_x x' ▸ 𝓕.mem x', 𝓕.V x', inferInstance, inferInstance, inferInstance, (𝓕.Φ x').withEnd _ (S' x') (hS x') (𝓕.rest_term_mem χ S' h1 hx'), rfl⟩
  · obtain ⟨U, hU, hF⟩ := hE x hx
    exact ⟨U, hU, hF.congr hx hU (𝓕.term_near χ S' hx fun x' hx' e => h ⟨x', hx', e⟩)⟩

/-! ## 4. The index -/

variable {hB : B.IsMatched} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}

/-- **The index of the operators with the new loops at the punctures of `s`.** -/
theorem index_term (h1 : ∀ x, (χ x).χ (𝓕.Φ x).x = 1) (hS : 𝓕.Adm S') (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U)
    {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) {ε : ℝ} (hε : 0 < ε) (hε' : ∀ x ∈ W.Γ, ε < W.w (m + 1) x) (s : Finset W.Γ) :
    ∀ D' : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ),
      (∀ m v y, B.ev hℓ m y (D' m v) = B.cr (𝓕.term χ S' s) (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) →
      fredholmIndex (D' m) = fredholmIndex (D m) + ∑ x ∈ s, (czE (𝓕.Φ x).J₀ (S' x) ε - czE (𝓕.Φ x).J₀ (𝓕.Φ x).loop ε) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro D' hD'
    have e : D' m = D m := ContinuousLinearMap.ext fun v => B.ev_inj fun y => by
      rw [hD, hD', term, Finset.sum_empty, add_zero]
    rw [e, Finset.sum_empty, add_zero]
  | insert x s hx ih =>
    intro D' hD'
    have z₀ := 𝓕.isZeroOrder_term χ S' hA s
    have z₁ := 𝓕.isZeroOrder_term χ S' hA (insert x s)
    obtain ⟨D₀, hD₀⟩ := exists_crOp hB z₀ hℓ
    have F₀ := ((isScFredholm_cr hB z₀ hℓ (𝓕.hasFrame_term χ S' h1 hS hE s) hD₀).2 m).1
    have F₁ := ((isScFredholm_cr hB z₁ hℓ (𝓕.hasFrame_term χ S' h1 hS hE (insert x s)) hD').2 m).1
    let Φ₀ := (𝓕.Φ x).withEnd (𝓕.term χ S' s) (𝓕.Φ x).loop (𝓕.Φ x).gap (𝓕.rest_term_notMem χ S' hx)
    obtain ⟨a, a', e⟩ := Φ₀.index_exchange z₀ z₁ (𝓕.mem_Γ x) (𝓕.mem x) (S' x) (hS x) (𝓕.rest_term_mem χ S' h1 (Finset.mem_insert_self x s))
      (fun y hy hyx => decaysAt_of_zero (by
        filter_upwards [𝓕.exTerm_near χ S' (x := x) hy fun h => hyx (h.trans (𝓕.at_x x).symm)] with z hz
        rw [term_insert 𝓕 χ S' hx, Pi.sub_apply, Pi.add_apply, hz, add_zero, sub_self])) hD₀ hD' F₀ F₁ hε (hε' _ (𝓕.mem_Γ x))
    have e1 : czE (𝓕.Φ x).J₀ (S' x) ε = ((S' x).shift (-ε)).cz a' := czE_eq a'
    have e2 : czE (𝓕.Φ x).J₀ (𝓕.Φ x).loop ε = (Φ₀.loop.shift (-ε)).cz a := czE_eq (S := (𝓕.Φ x).loop) a
    rw [e, ih D₀ hD₀, Finset.sum_insert hx, e1, e2]
    ring

/-- **All loops exchanged.** For admissible loops `S'_x` at the punctures there is a term of order zero `A'`, equal to `A` off a given neighbourhood `N` of the punctures, with the loops `S'_x` in the
frames `Φ_x`, and with frames at all points with weights; the operators `∂̄ + A'` are Fredholm and their index is `ind (∂̄ + A) + Σ_x (μ(Φ_{S'_x - ε}) - μ(Φ_{S_x - ε}))`. -/
theorem exists_exchange_all [Fintype W.Γ] (hS : 𝓕.Adm S') (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) {N : Set X.S} (hN : ∀ x ∈ W.Γ, N ∈ 𝓝 x) :
    ∃ A' : X.S → F →L[ℝ] E2 →L[ℝ] F, B.IsZeroOrder A' ∧ (∀ y ∉ N, A' y = A y) ∧ (∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A' U) ∧
      (∀ x k m, P1WiEnd k (W.w m (𝓕.Φ x).x) fun p => zoOf B A' (𝓕.Φ x).φ (𝓕.Φ x).Λ (𝓕.Φ x).Λ' (X.polar (𝓕.Φ x).φ p) - (S' x).1 (p.2 : S¹)) ∧
      ∀ (hB : B.IsMatched) {ℓ : ℕ} {hℓ : 2 ≤ ℓ} (m : ℕ) {D D' : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)},
        (∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) →
        (∀ m v y, B.ev hℓ m y (D' m v) = B.cr A' (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) → ∀ ε, 0 < ε → (∀ x ∈ W.Γ, ε < W.w (m + 1) x) →
        (D' m).IsFredholm ∧ fredholmIndex (D' m) = fredholmIndex (D m) + ∑ x, (czE (𝓕.Φ x).J₀ (S' x) ε - czE (𝓕.Φ x).J₀ (𝓕.Φ x).loop ε) := by
  classical
  have key : ∀ x, ∃ χ : W.Cut (𝓕.Φ x).U, χ.χ (𝓕.Φ x).x = 1 ∧ tsupport χ.χ ⊆ N := fun x => by
    obtain ⟨χ₀, h1⟩ := W.exists_cut (C := {(𝓕.Φ x).x}) isClosed_singleton ((𝓕.Φ x).isOpen.inter isOpen_interior)
      (singleton_subset_iff.2 ⟨𝓕.mem x, mem_interior_iff_mem_nhds.2 (hN _ (𝓕.mem_Γ x))⟩)
    exact ⟨⟨χ₀.χ, χ₀.smooth, χ₀.supp.trans inter_subset_left, χ₀.near⟩, h1 _ rfl, fun y hy => interior_subset (χ₀.supp hy).2⟩
  choose χ h1 h2 using key
  have hz := 𝓕.isZeroOrder_term χ S' hA Finset.univ
  have hF := 𝓕.hasFrame_term χ S' h1 hS hE Finset.univ
  refine ⟨𝓕.term χ S' Finset.univ, hz, fun y hy => ?_, hF, fun x k m => 𝓕.rest_term_mem χ S' h1 (Finset.mem_univ x) k m, fun hB ℓ hℓ m D D' hD hD' ε hε hε' =>
    ⟨((isScFredholm_cr hB hz hℓ hF hD').2 m).1, 𝓕.index_term χ S' h1 hS hA hE hD hε hε' Finset.univ D' hD'⟩⟩
  rw [term, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero fun x _ => (𝓕.Φ x).exTerm_off (χ := χ x) (S' x) fun h => hy (h2 x h), add_zero]

/-- **The normal form at the punctures**: a term `A'` with the loop `0` at every puncture, equal to `A` off a neighbourhood of the punctures, and
`ind (∂̄ + A) = ind (∂̄ + A') + Σ_x (μ(Φ_{S_x - ε}) + dim_ℂ V_x)`. -/
theorem exists_normal [Fintype W.Γ] (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) {N : Set X.S} (hN : ∀ x ∈ W.Γ, N ∈ 𝓝 x) :
    ∃ A' : X.S → F →L[ℝ] E2 →L[ℝ] F, B.IsZeroOrder A' ∧ (∀ y ∉ N, A' y = A y) ∧ (∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A' U) ∧
      (∀ x k m, P1WiEnd k (W.w m (𝓕.Φ x).x) fun p => zoOf B A' (𝓕.Φ x).φ (𝓕.Φ x).Λ (𝓕.Φ x).Λ' (X.polar (𝓕.Φ x).φ p)) ∧
      ∀ (hB : B.IsMatched) {ℓ : ℕ} {hℓ : 2 ≤ ℓ} (m : ℕ) {D D' : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)},
        (∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) →
        (∀ m v y, B.ev hℓ m y (D' m v) = B.cr A' (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) → ∀ ε, 0 < ε → (∀ x ∈ W.Γ, ε < W.w (m + 1) x) →
        (D' m).IsFredholm ∧ fredholmIndex (D m) = fredholmIndex (D' m) + ∑ x, (czE (𝓕.Φ x).J₀ (𝓕.Φ x).loop ε + ((𝓕.Φ x).J₀.cdim : ℤ)) := by
  obtain ⟨A', a1, a2, a3, a4, a5⟩ := 𝓕.exists_exchange_all (fun x => Mdl.zeroLoop (𝓕.V x)) 𝓕.adm_zero hA hE hN
  refine ⟨A', a1, a2, a3, fun x k m => (a4 x k m).congr (s₁ := 0) fun p _ => sub_zero _, fun hB ℓ hℓ m D D' hD hD' ε hε hε' => ?_⟩
  obtain ⟨h1, h2⟩ := a5 hB m hD hD' ε hε hε'
  refine ⟨h1, ?_⟩
  have h3 : ∀ x : W.Γ, czE (𝓕.Φ x).J₀ (Mdl.zeroLoop (𝓕.V x)) ε = -((𝓕.Φ x).J₀.cdim : ℤ) := fun x => czE_zero _ hε ((hε' x.1 x.2).trans (W.lt _ _))
  simp only [h3] at h2
  rw [h2, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero fun x _ => by ring, add_zero]

end PunctureFrames

end EndSystem.EndBundle

end SFT
