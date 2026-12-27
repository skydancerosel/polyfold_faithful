import SFT.Orientation.LocalGlue

/-!
# The gluing maps without the free ends

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15.

The total gluing of two floors takes the operator of the floors to the operator of the glued surface, up to compact operators. For the comparison of the orientations one needs the same for the operators with the loops `0` at all free ends. If the gluing maps are local near the free ends, the second statement follows from the first.

* `near_back`: one free end is changed back to the loop `0`; this is the inverse of `near_step`.
* `EndExchange.near_base`: all free ends.
* **`FreeEnds.base_of_full`**: for the operators on surfaces.
* **`IsSurfOr.free_of_full`**: `IsSurfOr.free` with a hypothesis on the operators of the two surfaces only.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold SFT.Fredholm
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

namespace SFT.Orientation

/-! ## 1. One free end -/

section Step

variable {K E F P R G H G₀ H₀ P₁ R₁ : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [CompleteSpace P₁] [NormedAddCommGroup R₁] [NormedSpace ℝ R₁] [CompleteSpace R₁]
  {A : (K × E) ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} {b : P ≃L[ℝ] P₁} {b' : R ≃L[ℝ] R₁} {T T' : FredholmOp E F} {S S' : FredholmOp G H} {S₀ : FredholmOp G₀ H₀} {U Z : FredholmOp P R} {U₁ Z₁ : FredholmOp P₁ R₁}
  {M : Splice E P E P} {M' : Splice F R F R} {C : Splice G P₁ G P₁} {C' : Splice H R₁ H R₁} (B : K →L[ℝ] F)

/-- **The gluing maps for the operators before the exchange** at a free end. -/
theorem near_back (sq : FreeSq A b M C) (sq' : FreeSqF Γ b' M' C') (n : Near A Γ (colsOp B T') (prodOp S' S₀)) (hZ : Near b b' Z Z₁) (h : SpliceCpt M M' T U T' Z) (k : SpliceCpt C C' S U₁ S' Z₁) : Near A Γ (colsOp B T) (prodOp S S₀) := by
  have n1 := ((near_colsEx B h).trans (n.sum hZ)).trans (near_glued (S₀ := S₀) k).symm
  refine Near.fst (A' := b) (Γ' := b') (T' := U) (S' := U₁) (Near.congr n1 (fun w => ?_) fun w => ?_)
  · obtain ⟨⟨v, x⟩, p⟩ := w
    obtain ⟨s1, s2⟩ := sq v x p
    refine (ContinuousLinearEquiv.symm_apply_eq _).2 ?_
    change (A (v, (M.equiv (x, p)).1), b (M.equiv (x, p)).2) = (((C.equiv ((A (v, x)).1, b p)).1, (A (v, x)).2), (C.equiv ((A (v, x)).1, b p)).2)
    rw [s1, ← s2]
  · obtain ⟨y, q⟩ := w
    obtain ⟨s1, s2⟩ := sq' y q
    refine (ContinuousLinearEquiv.symm_apply_eq _).2 ?_
    change (Γ (M'.equiv (y, q)).1, b' (M'.equiv (y, q)).2) = (((C'.equiv ((Γ y).1, b' q)).1, (Γ y).2), (C'.equiv ((Γ y).1, b' q)).2)
    rw [s1, ← s2]

end Step

namespace EndExchange

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] {K E F G H G₀ H₀ : Type*} {P R : ι → Type*} {P₁ R₁ : ι' → Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)]
  [∀ i, NormedAddCommGroup (P₁ i)] [∀ i, NormedSpace ℝ (P₁ i)] [∀ i, CompleteSpace (P₁ i)] [∀ i, NormedAddCommGroup (R₁ i)] [∀ i, NormedSpace ℝ (R₁ i)] [∀ i, CompleteSpace (R₁ i)]
  {D : EndExchange ι E F P R} {D' : EndExchange ι' G H P₁ R₁} {f : ι' ↪ ι} {s₀ : Finset ι} {B : K →L[ℝ] F} {S₀ : FredholmOp G₀ H₀} {A : (K × E) ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} {b : ∀ i, P (f i) ≃L[ℝ] P₁ i} {b' : ∀ i, R (f i) ≃L[ℝ] R₁ i}

/-- **The gluing maps without free ends**, from those for any set of free ends. -/
theorem near_base (notMem : ∀ i, f i ∉ s₀) (hZ : ∀ i, Near (b i) (b' i) (D.Z (f i)) (D'.Z i)) (sq : ∀ i, FreeSq A (b i) (D.A (f i)) (D'.A i)) (sq' : ∀ i, FreeSqF Γ (b' i) (D.A' (f i)) (D'.A' i)) :
    ∀ (s : Finset ι') (s' : Finset ι), s₀ ∪ s.map f = s' → Near A Γ (colsOp B (D.T s')) (prodOp (D'.T s) S₀) → Near A Γ (colsOp B (D.T s₀)) (prodOp (D'.T ∅) S₀) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rintro s' e n
    obtain rfl : s₀ = s' := by simpa using e
    exact n
  | insert i s hi ih =>
    rintro s' e n
    have hn : f i ∉ s₀ ∪ s.map f := fun h1 => (Finset.mem_union.1 h1).elim (notMem i) fun h2 => hi ((Finset.mem_map' f).1 h2)
    exact ih _ rfl (near_back B (sq i) (sq' i) n (hZ i) (D.cpt (s₀ ∪ s.map f) s' (f i) hn (by rw [← e, Finset.map_insert, Finset.union_insert])) (D'.cpt s (insert i s) i hi rfl))

end EndExchange

/-! ## 2. The operators on surfaces -/

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {ℓ m : ℕ} {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ}
  {K G₀ H₀ : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [FiniteDimensional ℝ K] [CompleteSpace K] [CompleteSpace G₀] [CompleteSpace H₀]
  {𝓕 : B.PunctureFrames A} {S : (K × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × G₀} {Γ : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × H₀}
  {evK : X.S → (K × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →ₗ[ℝ] F} {𝒞 : Cuts 𝓕 hB hℓ m}
  [DecidableEq W.Γ] [Fintype W.Γ] [DecidableEq W'.Γ] [Fintype W'.Γ] {h : IsCxMatched B} {h' : IsCxMatched B'} {hA : B.IsZeroOrder A} {hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U} {hA' : B'.IsZeroOrder A'} {hE' : ∀ x ∈ W'.pts, ∃ U, x ∈ U ∧ HasFrame B' A' U}
  {s₀ : Finset W.Γ} {b : K →L[ℝ] (B.sp ℓ hℓ) m} {S₀ : FredholmOp G₀ H₀}

/-- **The gluing maps for the operators with the loops `0` at the free ends**, from those for the operators of the two surfaces. -/
theorem FreeEnds.base_of_full (e : FreeEnds a) (h1 : ∀ i, tsupport (𝒞.χ (e.f i)).χ ⊆ a.τ.target) (h2 : ∀ i, tsupport (𝒞.C (e.f i)).χ.χ ⊆ a.τ.target) (hS : LocalS a hℓ S evK) (hΓ : LocalF a hℓ Γ) (hs : ∀ i, e.f i ∉ s₀) (hs' : s₀ ∪ Finset.univ.map e.f = Finset.univ)
    (n : Near S Γ (colsOp b (crF m hB hℓ hA hE)) (prodOp (crF m hB' hℓ hA' hE') S₀)) : Near S Γ (colsOp b ((surfEx 𝒞 hA hE).T s₀)) (prodOp ((surfEx (e.cuts 𝒞 h1 h2 hB') hA' hE').T ∅) S₀) := by
  refine EndExchange.near_base (D := surfEx 𝒞 hA hE) (D' := surfEx (e.cuts 𝒞 h1 h2 hB') hA' hE') (b := e.endE 𝓕 m (two_le' hℓ m)) (b' := e.endE 𝓕 m (two_le hℓ m)) hs (e.near_zero 𝓕 m ℓ hℓ)
    (fun i => hS.freeSq a (e.mem i) (e.at_x 𝓕 i) (Or.inl (𝓕.mem_Γ _)) (𝓕.mem _) (e.supp_target h2 i) (𝒞.M (e.f i)) ((e.cuts 𝒞 h1 h2 hB').M i)) (fun i => hΓ.freeSq a (e.mem i) (e.at_x 𝓕 i) (Or.inl (𝓕.mem_Γ _)) (𝓕.mem _) (e.supp_target h2 i) (𝒞.M (e.f i)) ((e.cuts 𝒞 h1 h2 hB').M i))
    Finset.univ Finset.univ hs' ?_
  rwa [surfEx_univ, surfEx_univ]

/-- **The free ends of a glued surface**, `IsSurfOr.free`, with a hypothesis on the gluing maps for the operators of the two surfaces only. -/
theorem IsSurfOr.free_of_full (e : FreeEnds a) (h1 : ∀ i, tsupport (𝒞.χ (e.f i)).χ ⊆ a.τ.target) (h2 : ∀ i, tsupport (𝒞.C (e.f i)).χ.χ ⊆ a.τ.target) (hS : LocalS a hℓ S evK) (hΓ : LocalF a hℓ Γ) (hs : ∀ i, e.f i ∉ s₀) (hs' : s₀ ∪ Finset.univ.map e.f = Finset.univ)
    (n : Near S Γ (colsOp b (crF m hB hℓ hA hE)) (prodOp (crF m hB' hℓ hA' hE') S₀)) (h₀ : IsIso S₀) (κ : Or (zK K)) {u : EndOrs 𝓕 m ℓ} {l₀ : List W.Γ} {r₀ : Or ((surfEx 𝒞 hA hE).T s₀)} (hr₀ : EndExchange.Glued (surfStart 𝒞 h hA hE u) l₀ s₀ r₀)
    (neck : totGlueOr (e.base_of_full h1 h2 hS hΓ hs hs' n) h₀ (colsOr b κ r₀) = (surfStart (e.cuts 𝒞 h1 h2 hB') h' hA' hE' (e.ends hℓ u)).c) {l : List W'.Γ} (hl : ∀ i, i ∈ l) {r : Or (crF m hB hℓ hA hE)} (hr : IsSurfOr 𝒞 h hA hE u (l.map e.f ++ l₀) r)
    (𝒞' : Cuts (e.frames 𝓕) hB' hℓ m) : IsSurfOr 𝒞' h' hA' hE' (e.ends hℓ u) l (totGlueOr n h₀ (colsOr b κ r)) :=
  IsSurfOr.free a e h1 h2 hS hΓ hs hs' (e.base_of_full h1 h2 hS hΓ hs hs' n) h₀ κ hr₀ neck hl hr n 𝒞'

end SFT.Orientation
