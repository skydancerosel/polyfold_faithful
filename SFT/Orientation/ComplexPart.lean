import SFT.Orientation.BundleMaps

/-!
# The complex orientation of the operator with the loops `0`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the operator which is obtained by gluing in operators at all ends is homotopic to a complex linear one).

* `cplxOr`: let `T` be a Fredholm operator between spaces with complex structures `J_E`, `J_F`, and `T J_E - J_F T` compact. Then `½ (T - J_F T J_E)` is complex linear and differs from `T` by a compact operator,
  and `T` has the orientation which is carried over from the complex orientation. `cplxOr_eq`: every complex linear operator in the class of `T` gives this orientation. `tr_cplxOr`, `glue_cplxOr`: it is preserved by compact perturbations and by
  complex linear isomorphisms.
* `secJ`, `formJ`: multiplication with the complex structure of the bundle, on the sections and on the forms over a surface.
* **`isCompactOperator_crF_J`**: if the loops of `∂̄ + A` are `0` in frames at all punctures, `∂̄ + A` commutes with the complex structures up to compact operators. **`surfCx`**: the orientation of this operator.
* `isCxMatched_mapBundle`: the condition at the nodal points holds for the bundles `(a, u)^* T(ℝ × Q)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

namespace SFT.Orientation

/-! ## 1. Operators which are complex linear up to compact operators -/

section Abstract

variable {E F G K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
variable {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} {JG : G →L[ℝ] G} {JK : K →L[ℝ] K} {T S : FredholmOp E F}

/-- In the class of `T` there is a complex linear operator. -/
theorem exists_cplx (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hc : IsCompactOperator (T.1 ∘L JE - JF ∘L T.1)) : ∃ R : FredholmOp E F, (∀ v, R.1 (JE v) = JF (R.1 v)) ∧ Cpt R T := by
  let R₀ : E →L[ℝ] F := (1 / 2 : ℝ) • (T.1 - JF ∘L (T.1 ∘L JE))
  have e : R₀ - T.1 = (-(1 / 2 : ℝ) • JF : F →L[ℝ] F) ∘L (T.1 ∘L JE - JF ∘L T.1) := ContinuousLinearMap.ext fun v => by
    change (1 / 2 : ℝ) • (T.1 v - JF (T.1 (JE v))) - T.1 v = (-(1 / 2 : ℝ)) • JF (T.1 (JE v) - JF (T.1 v))
    rw [map_sub, hJF]; module
  have h1 : IsCompactOperator (R₀ - T.1) := by rw [e]; exact hc.clm_comp (-(1 / 2 : ℝ) • JF : F →L[ℝ] F)
  have h2 : R₀.IsFredholm := by
    have := isFredholm_add_isCompactOperator T.2 h1
    rwa [add_sub_cancel] at this
  refine ⟨⟨R₀, h2⟩, fun v => ?_, Cpt.symm (T := T) (S := ⟨R₀, h2⟩) h1⟩
  change (1 / 2 : ℝ) • (T.1 (JE v) - JF (T.1 (JE (JE v)))) = JF ((1 / 2 : ℝ) • (T.1 v - JF (T.1 (JE v))))
  rw [hJE, map_neg, map_neg, map_smul, map_sub, hJF]; module

/-- **The complex orientation of an operator which is complex linear up to compact operators.** -/
def cplxOr (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hc : IsCompactOperator (T.1 ∘L JE - JF ∘L T.1)) : Or T :=
  tr (exists_cplx hJE hJF hc).choose_spec.2 (cxOr hJE hJF (exists_cplx hJE hJF hc).choose_spec.1)

/-- **Every complex linear operator in the class of `T` gives this orientation.** -/
theorem cplxOr_eq (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hc : IsCompactOperator (T.1 ∘L JE - JF ∘L T.1)) {R : FredholmOp E F} (hR : ∀ v, R.1 (JE v) = JF (R.1 v)) (h : Cpt R T) :
    tr h (cxOr hJE hJF hR) = cplxOr hJE hJF hc := by
  obtain ⟨h1, h2⟩ := (exists_cplx hJE hJF hc).choose_spec
  rw [cplxOr, ← tr_cxOr (h.trans h2.symm) hJE hJF hR h1, tr_trans]

/-- For a complex linear operator it is the complex orientation. -/
theorem cplxOr_of_complex (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hc : IsCompactOperator (T.1 ∘L JE - JF ∘L T.1)) (hT : ∀ v, T.1 (JE v) = JF (T.1 v)) : cplxOr hJE hJF hc = cxOr hJE hJF hT := by
  rw [← cplxOr_eq hJE hJF hc hT (Cpt.refl T), tr_self]

/-- **It is preserved by compact perturbations.** -/
theorem tr_cplxOr (h : Cpt T S) (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hc : IsCompactOperator (T.1 ∘L JE - JF ∘L T.1)) (hc' : IsCompactOperator (S.1 ∘L JE - JF ∘L S.1)) : tr h (cplxOr hJE hJF hc) = cplxOr hJE hJF hc' := by
  obtain ⟨R, h1, h2⟩ := exists_cplx hJE hJF hc
  rw [← cplxOr_eq hJE hJF hc h1 h2, ← cplxOr_eq hJE hJF hc' h1 (h2.trans h), tr_trans]

/-- **It is preserved by complex linear isomorphisms.** -/
theorem glue_cplxOr {S : FredholmOp G K} {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] K} (h : Near A Γ T S) (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hJG : ∀ v, JG (JG v) = -v) (hJK : ∀ v, JK (JK v) = -v)
    (hc : IsCompactOperator (T.1 ∘L JE - JF ∘L T.1)) (hc' : IsCompactOperator (S.1 ∘L JG - JK ∘L S.1)) (hA : ∀ v, A (JE v) = JG (A v)) (hΓ : ∀ v, Γ (JF v) = JK (Γ v)) : glue h (cplxOr hJE hJF hc) = cplxOr hJG hJK hc' := by
  obtain ⟨R, h1, h2⟩ := exists_cplx hJE hJF hc
  have k1 : ∀ v, (conjOp A Γ R).1 (JG v) = JK ((conjOp A Γ R).1 v) := fun v => by
    obtain ⟨w, rfl⟩ := A.surjective v
    rw [← hA, conjOp_spec, conjOp_spec, h1, hΓ]
  have n2 : Near (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ F) R T := near_refl h2
  have n3 : Cpt (conjOp A Γ R) S := (Cpt.conj A Γ (conjOp_spec A Γ R) (conjOp_spec A Γ T) h2).trans h
  have n4 : Near A Γ R S := n3
  rw [← cplxOr_eq hJE hJF hc h1 h2, ← cplxOr_eq hJG hJK hc' k1 n3, ← glue_refl_eq_tr h2]
  rw [glue_glue n2 h (n2.trans h), glue_congr (n2.trans h) n4 (fun _ => rfl) fun _ => rfl, ← glue_complex (near_of_eq (conjOp_spec A Γ R)) hJE hJF hJG hJK h1 k1 hA hΓ, glue_eq_conjOr _ (conjOp_spec A Γ R)]
  rfl

/-- The index is even. -/
theorem even_par_cplx (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hc : IsCompactOperator (T.1 ∘L JE - JF ∘L T.1)) : Even (par T) := by
  obtain ⟨R, h1, h2⟩ := exists_cplx hJE hJF hc
  have h3 := Near.even_par (near_refl h2)
  exact (Nat.even_add.1 h3).2 (even_par_of_complex hJE hJF h1)

end Abstract

/-! ## 2. The complex structures of the sections and of the forms -/

open EndSystem EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {B : W.EndBundle F} {B' : W.EndBundle F'} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X.S → F' →L[ℝ] E2 →L[ℝ] F'} {ℓ m : ℕ} {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ}

variable (m hB) in
/-- **`h ↦ K h`** on the sections. -/
def secJ (h : IsCxMatched B) (hℓ : 2 ≤ ℓ) : (sec hB ℓ hℓ) m →L[ℝ] (sec hB ℓ hℓ) m := (BunMap.J h).secMap m hB hB hℓ

variable (m) in
/-- **`ξ ↦ K ξ`** on the forms. -/
def formJ (h : IsCxMatched B) (hℓ : 2 ≤ ℓ) : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m := (BunMap.J h).formMap m hℓ

lemma secJ_sq (h : IsCxMatched B) (hℓ : 2 ≤ ℓ) (v : (sec hB ℓ hℓ) m) : secJ m hB h hℓ (secJ m hB h hℓ v) = -v := BunMap.sev_ext fun y hy => by
  rw [secJ, BunMap.secMap_apply, BunMap.secMap_apply, map_neg]
  change B.K y (B.K y _) = _
  rw [B.K_K y hy, sev_proj]

lemma formJ_sq (h : IsCxMatched B) (hℓ : 2 ≤ ℓ) (v : (B.sp ℓ hℓ) m) : formJ m h hℓ (formJ m h hℓ v) = -v := BunMap.ev_ext fun y hy u => by
  rw [formJ, BunMap.formMap_apply, BunMap.formMap_apply, map_neg]
  change B.K y (B.K y _) = -_
  rw [B.K_K y hy]; exact congrArg Neg.neg (BunMap.ev_P v hy u)

/-! ## 3. The operator with the loops `0` -/

/-- Decay at the punctures is enough. -/
theorem BunMap.decays_of_punct {g : BunMap B B'} (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (h : ∀ x ∈ W.Γ, DecaysAtTo W (g.term A A') x) : DecaysTo W (g.term A A') := fun x hx => by
  by_cases hΓ : x ∈ W.Γ
  · exact h x hΓ
  · obtain ⟨φ, hφ, -, h1⟩ := (g.isZeroOrder_term hA hA').bdd x hx
    exact ⟨φ, hφ, h1 hΓ⟩

/-- **The operator has the loop `0` at every puncture**, in some frame. -/
def ZeroEnds (B : W.EndBundle F) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) : Prop :=
  ∀ x ∈ W.Γ, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V) (Φ : B.Frame V A), Φ.x = x ∧ Φ.x ∈ Φ.U ∧ Φ.S = 0

/-- The commutator with the complex structure decays. -/
theorem decays_J (h : IsCxMatched B) (hA : B.IsZeroOrder A) (hZ : ZeroEnds B A) : DecaysTo W ((BunMap.J h).term A A) :=
  BunMap.decays_of_punct hA hA fun x hx => by
    obtain ⟨V, _, _, _, Φ, rfl, hU, hS⟩ := hZ x hx
    refine BunMap.decaysAt_term Φ Φ rfl rfl hA hA hU hU (Or.inl hx) (γ₀ := Φ.J₀.J) (fun k m => ?_) fun t => by rw [hS]; ext v; simp
    obtain ⟨s, hs⟩ := Φ.exists_ge (Φ.isOpen.mem_nhds hU)
    refine (end_zero (W.w_pos m Φ.x).le).congr (s₁ := s) fun p hp => ?_
    obtain ⟨-, h2, h3⟩ := hs p hp
    ext v
    change _ = Φ.Λ' _ (B.K _ (Φ.Λ _ v)) - Φ.J₀.J v
    rw [Φ.cplx _ h2 h3, Φ.inv _ h2 h3, sub_self]; rfl

/-- **`∂̄ + A` commutes with the complex structures up to compact operators.** -/
theorem isCompactOperator_crF_J (h : IsCxMatched B) (hA : B.IsZeroOrder A) (hE) (hZ : ZeroEnds B A) :
    IsCompactOperator ((crF m hB hℓ hA hE).1 ∘L secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) - formJ m h hℓ ∘L (crF m hB hℓ hA hE).1) :=
  (BunMap.J h).isCompactOperator_crF hA hA hE hE (decays_J h hA hZ)

variable (m hB hℓ) in
/-- **The complex orientation of the operator with the loops `0`.** -/
def surfCx (h : IsCxMatched B) (hA : B.IsZeroOrder A) (hE) (hZ : ZeroEnds B A) : Or (crF m hB hℓ hA hE) :=
  cplxOr (secJ_sq h _) (formJ_sq h hℓ) (isCompactOperator_crF_J h hA hE hZ)

/-- **An isomorphism of the bundles takes these orientations to each other.** -/
theorem glue_surfCx {g : BunMap B B'} {g' : BunMap B' B} (i : BunMap.IsInv g g') (i' : BunMap.IsInv g' g) (h : IsCxMatched B) (h' : IsCxMatched B') (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (hE hE') (hZ : ZeroEnds B A) (hZ' : ZeroEnds B' A')
    (hd : DecaysTo W (g.term A A')) : glue (BunMap.near_crF (m := m) (hB := hB) (hB' := hB') (hℓ := hℓ) i i' hA hA' hE hE' hd) (surfCx m hB hℓ h hA hE hZ) = surfCx m hB' hℓ h' hA' hE' hZ' :=
  glue_cplxOr _ _ _ _ _ _ _ (fun v => BunMap.sev_ext fun y hy => by
    change sev hB' _ m y (g.secMap m hB hB' _ ((BunMap.J h).secMap m hB hB _ v)) = sev hB' _ m y ((BunMap.J h').secMap m hB' hB' _ (g.secMap m hB hB' _ v))
    simp only [BunMap.secMap_apply]
    exact g.cplx y hy _) fun v => BunMap.ev_ext fun y hy u => by
    change B'.ev hℓ m y (g.formMap m hℓ ((BunMap.J h).formMap m hℓ v)) u = B'.ev hℓ m y ((BunMap.J h').formMap m hℓ (g.formMap m hℓ v)) u
    simp only [BunMap.formMap_apply]
    exact g.cplx y hy _

/-- The index of this operator is even. -/
theorem even_par_surf (h : IsCxMatched B) (hA : B.IsZeroOrder A) (hE) (hZ : ZeroEnds B A) : Even (par (crF m hB hℓ hA hE)) := even_par_cplx (secJ_sq h _) (formJ_sq h hℓ) (isCompactOperator_crF_J h hA hE hZ)

/-! ## 4. The bundles of the maps -/

section Maps

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : SFT.Fredholm.Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u)

/-- **The complex structure of `(a, u)^* T(ℝ × Q)` at the nodal points.** -/
theorem isCxMatched_mapBundle : IsCxMatched (mapBundle 𝒜 h) where
  lim x hx hΓ := by
    obtain ⟨φ, h1, h2⟩ := h.lim_node 𝒜 hx hΓ
    exact ⟨φ, h1, fun k m _ => h2 𝒜.contDiff_aK k m⟩
  pair x y hxy := by rw [mapBundle_K, mapBundle_K, h.pair x y hxy]

end Maps

end SFT.Orientation
