import SFT.Building.IndexCloseFormula

/-!
# The index formula for a given operator on the trivial bundle

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`exists_index_formula` constructs one operator with prescribed loops at the punctures. Here the operator is given: `A` is a term of order zero on the trivial bundle with fibre the complex vector
space `F`, and at every puncture `x` there are a holomorphic coordinate `φ_x`, a complex isomorphism `e_x : V_x → F` with a constant value, and an admissible loop `S_x` of symmetric maps of `V_x`
such that `2 A(∂_s)`, read with `e_x`, converges to `S_x(t)`.

* `TrivEnds`: the coordinates `φ_x` and the isomorphisms `e_x`. `TrivEnds.frames`: the frames of the trivial bundle at the punctures; the loop of `∂̄` in them is `0`.
* `TrivEnds.HasLoops`: the convergence `2 A(∂_s) → S_x`. `TrivEnds.isAsymptotic`: then `∂̄ + A` has asymptotic forms at all punctures.
* `decaysAt_node`: two terms of order zero differ at the nodal points by a term which decays.
* **`TrivEnds.index_formula`**: `ind (∂̄ + A) = 2n (1 + #N - g_a - #W.D) - n #Γ + Σ_x μ(Φ_{S_x - ε})` for every such `A`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)
open SFT.Node (eq_zero_of_mem_specSet)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X}

/-! ## 1. The nodal points -/

/-- Decay in another holomorphic coordinate, with a bounded factor. -/
lemma end_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x)
    {g : X.S → E →L[ℝ] E} {M : ℝ × ℝ → E →L[ℝ] E} (hM : BddEnd M) {d : ℝ} (h : ∀ k, P1WiEnd k d fun p => g (X.polar φ' p)) (k : ℕ) :
    P1WiEnd k d fun p => M p ∘L g (X.polar φ p) := by
  have h3 : EndClass (k + 2) d (fun p => g (X.polar φ' p)) 0 := P1WiEnd.congr (s₁ := 0) (h (k + 2)) fun p _ => (sub_zero _).symm
  have h4 : P1WiEnd (k + 2) d fun p => g (X.polar φ p) - 0 := NodedSurface.endClass_change hφ' hφ h3
  refine ((hM.clm (ContinuousLinearMap.compL ℝ E E E)).mul_end (P1WiEnd.mono (Nat.le_add_right k 2) h4)).congr (s₁ := 0) fun p _ => ?_
  rw [sub_zero]; rfl

/-- **Two terms of order zero** differ at a nodal point by a term which decays. -/
theorem decaysAt_node {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A A' : X.S → F →L[ℝ] E2 →L[ℝ] F}
    (hA : B.IsZeroOrder A) (hA' : B.IsZeroOrder A') {x : X.S} (hx : x ∈ W.pts) (hΓ : x ∉ W.Γ) : DecaysAt W (A - A') x := by
  obtain ⟨φ, hφ, -, h1⟩ := hA.bdd x hx
  obtain ⟨φ', hφ', -, h2⟩ := hA'.bdd x hx
  obtain ⟨M, hM, s, hs⟩ := hA'.change hx hφ' hφ
  refine ⟨φ, hφ, fun k m => ?_⟩
  have h5 := end_change hφ hφ' (g := fun y => ContinuousLinearMap.apply ℝ F (X.ds φ' y) ∘L A' y) hM (fun k => h2 hΓ k m) k
  refine (end_sub (h1 hΓ k m) h5).congr (s₁ := s) fun p hp => ?_
  beta_reduce
  rw [hs p hp]
  ext v; simp

/-! ## 2. Constant frames of the trivial bundle -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable (W F) in
/-- **Coordinates and constant complex frames** of the trivial bundle at the punctures. -/
structure TrivEnds where
  V : W.Γ → Type
  [i₁ : ∀ x, NormedAddCommGroup (V x)]
  [i₂ : ∀ x, InnerProductSpace ℝ (V x)]
  [i₃ : ∀ x, FiniteDimensional ℝ (V x)]
  φ : W.Γ → OpenPartialHomeomorph X.S ℂ
  hφ : ∀ x, X.IsHolChart (φ x) x.1
  J : ∀ x, ComplexStr (V x)
  e : ∀ x, V x ≃L[ℝ] F
  cplx : ∀ x v, e x ((J x).J v) = Complex.I • e x v

attribute [instance] TrivEnds.i₁ TrivEnds.i₂ TrivEnds.i₃

namespace TrivEnds

variable (T : TrivEnds W F)

lemma zoOf_const {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (φ : OpenPartialHomeomorph X.S ℂ) (e : V →L[ℝ] F) (e' : F →L[ℝ] V) (y : X.S) :
    zoOf (triv W F) A φ (fun _ => e) (fun _ => e') y = e' ∘L ((2 : ℝ) • (ContinuousLinearMap.apply ℝ F (X.ds φ y) ∘L A y) ∘L e) := by
  have h : X.d (fun _ : X.S => e) y = 0 := mfderiv_const
  rw [zoOf, h]
  ext v; simp

/-- **The frame of the trivial bundle at `x`** with the constant value `e_x`. -/
def frame (x : W.Γ) : (triv W F).Frame (T.V x) 0 where
  φ := T.φ x
  x := x.1
  hφ := T.hφ x
  U := (T.φ x).source ∩ (W.pts \ {x.1})ᶜ
  isOpen := (T.φ x).open_source.inter (W.finite_pts.subset sdiff_subset).isClosed.isOpen_compl
  sub := inter_subset_left
  pt y hy hW := by_contra fun h => hy.2 ⟨hW, h⟩
  off := Or.inl (Or.inl x.2)
  J₀ := T.J x
  S := 0
  symm := (Mdl.zeroLoop (T.V x)).2.1
  smooth_S := (Mdl.zeroLoop (T.V x)).2.2
  gap m μ hμ h := h.2.ne (eq_zero_of_mem_specSet hμ (by rw [abs_of_neg h.2]; linarith [h.1, W.lt m x.1]))
  Λ := fun _ => (T.e x : T.V x →L[ℝ] F)
  Λ' := fun _ => ((T.e x).symm : F →L[ℝ] T.V x)
  smooth _ _ _ := contMDiffAt_const
  smooth' _ _ _ := contMDiffAt_const
  bdd _ := .const _
  bdd' _ := .const _
  inv _ _ _ v := (T.e x).symm_apply_apply v
  proj _ _ _ v := (T.e x).apply_symm_apply v
  cplx _ _ _ v := (T.cplx x v).symm
  rest _ k m := (end_zero (W.w_pos m x.1).le).congr (s₁ := 0) fun p _ => by
    rw [zoOf_const]; ext v; simp

/-- **The frames of the trivial bundle at the punctures.** -/
def frames : (triv W F).PunctureFrames 0 where
  V := T.V
  Φ := T.frame
  at_x _ := rfl
  mem x := ⟨(T.hφ x).1, fun h => h.2 rfl⟩

lemma loop_frames (x : W.Γ) : (T.frames.Φ x).loop = Mdl.zeroLoop _ := rfl

/-- **The loops of the operator `∂̄ + A`**: at every puncture `2 A(∂_s) → S_x(t)` in the constant frame. -/
def HasLoops (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (S : ∀ x, SmLoop (T.V x)) : Prop := ∀ (x : W.Γ) k m, P1WiEnd k (W.w m x.1) fun p =>
  zoOf (triv W F) A (T.φ x) (fun _ => (T.e x : T.V x →L[ℝ] F)) (fun _ => ((T.e x).symm : F →L[ℝ] T.V x)) (X.polar (T.φ x) p) - (S x).1 (p.2 : S¹)

variable {T} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {S : ∀ x, SmLoop (T.V x)}

/-- The limit of `A(∂_s)`. -/
def lim (T : TrivEnds W F) (S : ∀ x, SmLoop (T.V x)) (x : W.Γ) (t : ℝ) : F →L[ℝ] F :=
  (1 / 2 : ℝ) • ((T.e x : T.V x →L[ℝ] F) ∘L ((S x).1 (t : S¹) ∘L ((T.e x).symm : F →L[ℝ] T.V x)))

theorem HasLoops.lim_A (h : T.HasLoops A S) (x : W.Γ) (k m : ℕ) :
    P1WiEnd k (W.w m x.1) fun p => ContinuousLinearMap.apply ℝ F (X.ds (T.φ x) (X.polar (T.φ x) p)) ∘L A (X.polar (T.φ x) p) - T.lim S x p.2 := by
  let C : (T.V x →L[ℝ] T.V x) →L[ℝ] F →L[ℝ] F := (1 / 2 : ℝ) • ((ContinuousLinearMap.compL ℝ F (T.V x) F (T.e x : T.V x →L[ℝ] F)) ∘L
    (ContinuousLinearMap.compL ℝ F (T.V x) (T.V x)).flip ((T.e x).symm : F →L[ℝ] T.V x))
  refine ((h x k m).clm C).congr (s₁ := 0) fun p _ => ?_
  rw [zoOf_const, map_sub]
  have e1 : ∀ R : T.V x →L[ℝ] T.V x, C R = (1 / 2 : ℝ) • ((T.e x : T.V x →L[ℝ] F) ∘L (R ∘L ((T.e x).symm : F →L[ℝ] T.V x))) := fun R => rfl
  rw [e1, e1]
  refine congrArg₂ _ ?_ rfl
  ext v
  simp [smul_smul]

/-- **The asymptotic form of `∂̄ + A` at a puncture.** -/
def HasLoops.asymForm (h : T.HasLoops A S) (hS : T.frames.Adm S) (x : W.Γ) : (triv W F).AsymForm (T.V x) A x.1 where
  φ := T.φ x
  hφ := T.hφ x
  J₀ := T.J x
  S := (S x).1
  symm := (S x).2.1
  smooth_S := (S x).2.2
  gap := hS x
  G _ := (T.e x : T.V x →L[ℝ] F)
  L _ := ((T.e x).symm : F →L[ℝ] T.V x)
  a := T.lim S x
  smooth_G := contDiff_const
  smooth_L := contDiff_const
  smooth_a := (contDiff_const (c := (1 / 2 : ℝ))).smul (contDiff_const.clm_comp ((S x).2.2.clm_comp contDiff_const))
  per_G _ := rfl
  per_L _ := rfl
  per_a t := by simp only [lim, AddCircle.coe_add_period]
  inv _ v := (T.e x).symm_apply_apply v
  lim_P k m := (end_zero (W.w_pos m x.1).le).congr (s₁ := 0) fun p _ => by ext v; simp [triv_P]
  lim_K k m := (end_zero (W.w_pos m x.1).le).congr (s₁ := 0) fun p _ => by ext v; simp [triv_K, T.cplx]
  lim_A := h.lim_A x
  eq_S t v := by simp [lim, smul_smul]

theorem HasLoops.isAsymptotic (h : T.HasLoops A S) (hS : T.frames.Adm S) : (triv W F).IsAsymptotic A :=
  ⟨fun x hx => ⟨T.V ⟨x, hx⟩, _, _, _, ⟨h.asymForm hS ⟨x, hx⟩⟩⟩, (isAsymptotic_const W (frameMulI F) frameMulI_sq).node⟩

/-- **Two terms with the same loops** differ by a term which decays at all ends. -/
theorem HasLoops.decays {A' : X.S → F →L[ℝ] E2 →L[ℝ] F} (h : T.HasLoops A S) (h' : T.HasLoops A' S) (hA : (triv W F).IsZeroOrder A) (hA' : (triv W F).IsZeroOrder A') :
    Decays W (A - A') := fun x hx => by
  by_cases hΓ : x ∈ W.Γ
  · refine ⟨T.φ ⟨x, hΓ⟩, T.hφ ⟨x, hΓ⟩, fun k m => ?_⟩
    refine (end_sub (h.lim_A ⟨x, hΓ⟩ k m) (h'.lim_A ⟨x, hΓ⟩ k m)).congr (s₁ := 0) fun p _ => ?_
    ext v; simp
  · exact decaysAt_node hA hA' hx hΓ

/-- **The index formula for the trivial bundle.** Let `A` be a term of order zero with the admissible loops `S_x` at the punctures, in constant complex frames. Then every operator given by
`∂̄ + A` on the decaying sections is Fredholm, on every level, and with `n = dim_ℂ F` and small `ε > 0`

  `ind (∂̄ + A) = 2n (1 + #N - g_a - #W.D) - n #Γ + Σ_x μ(Φ_{S_x - ε})`. -/
theorem index_formula [Nonempty X.S] [Fintype W.Γ] (hA : (triv W F).IsZeroOrder A) (hS : T.frames.Adm S) (h : T.HasLoops A S) {ℓ : ℕ} {hℓ : 2 ≤ ℓ} (m : ℕ)
    {D : ScOperator (sec (isMatched_triv W F) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((triv W F).sp ℓ hℓ)}
    (hD : ∀ m v y, (triv W F).ev hℓ m y (D m v) = (triv W F).cr A (fun z => sev (isMatched_triv W F) (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    {ε : ℝ} (hε : 0 < ε) (hε' : ∀ x ∈ W.Γ, ε < W.w (m + 1) x) :
    (D m).IsFredholm ∧ fredholmIndex (D m) =
      2 * finrank ℂ F * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) - finrank ℂ F * W.Γ.ncard + ∑ x, czE (T.J x) (S x) ε := by
  obtain ⟨A', a1, -, a2, a3⟩ := exists_index_formula T.frames T.loop_frames S hS (N := univ) fun _ _ => univ_mem
  have h' : T.HasLoops A' S := fun x k m => a2 x k m
  obtain ⟨D', hD'⟩ := exists_crOp (isMatched_triv W F) a1 hℓ
  have h1 := index_eq_of_decays (isMatched_triv W F) hA a1 (h.decays h' hA a1) (h.isAsymptotic hS) hD hD' m
  have h2 := a3 m hD' ε hε hε'
  exact ⟨((isScFredholm_of_ends _ hA hℓ (h.isAsymptotic hS) hD).2 m).1, h1.2.symm.trans h2.2⟩

end TrivEnds

end SFT.EndSystem.EndBundle
