import SFT.Building.IndexAddPart
import SFT.Building.IndexOrbitClosed

/-!
# The index is additive over the parts of the surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. If the surface is a union of disjoint open and closed parts, and no nodal pair has its points
in different parts, then the Cauchy–Riemann operator with asymptotic constants is the direct sum of the operators on the parts.

* `index_pi`: the index of a direct sum of Fredholm operators.
* **`EndSystem.Partition.exists_split`**: the isomorphisms of the domains and of the targets.
* **`EndSystem.Partition.index_crFull`**: the operator is a Fredholm operator if the operators on the parts are, and its index is the sum of their indices.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. Direct sums of Fredholm operators -/

section Pi

variable {I : Type} [Fintype I] {E F : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

theorem linIndex_pi (L : ∀ i, E i →ₗ[ℝ] F i) (h : ∀ i, HasFiniteIndex (L i)) :
    HasFiniteIndex (LinearMap.pi fun i => L i ∘ₗ LinearMap.proj i) ∧ linIndex (LinearMap.pi fun i => L i ∘ₗ LinearMap.proj i) = ∑ i, linIndex (L i) := by
  classical
  have h1 : ∀ i, FiniteDimensional ℝ (LinearMap.ker (L i)) := fun i => (h i).finite_ker
  have h2 : ∀ i, FiniteDimensional ℝ (F i ⧸ LinearMap.range (L i)) := fun i => (h i).finite_coker
  let e1 : LinearMap.ker (LinearMap.pi fun i => L i ∘ₗ LinearMap.proj i) ≃ₗ[ℝ] ∀ i, LinearMap.ker (L i) :=
    { toFun := fun x i => ⟨x.1 i, congrFun x.2 i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨fun i => (x i).1, funext fun i => (x i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e : LinearMap.range (LinearMap.pi fun i => L i ∘ₗ LinearMap.proj i) = Submodule.pi univ fun i => LinearMap.range (L i) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩ i -
      exact ⟨x i, rfl⟩
    · intro hy
      choose x hx using fun i => hy i (mem_univ i)
      exact ⟨x, funext hx⟩
  let e2 := (Submodule.quotEquivOfEq _ _ e).trans (Submodule.quotientPi fun i => LinearMap.range (L i))
  refine ⟨⟨Module.Finite.equiv e1.symm, Module.Finite.equiv e2.symm⟩, ?_⟩
  rw [linIndex, e1.finrank_eq, e2.finrank_eq, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  push_cast
  rw [← Finset.sum_sub_distrib]
  rfl

/-- **The index of a direct sum of Fredholm operators**, up to isomorphisms. -/
theorem index_pi [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)] {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    (S : E' ≃L[ℝ] ∀ i, E i) (T : F' ≃L[ℝ] ∀ i, F i) {L' : E' →L[ℝ] F'} (L : ∀ i, E i →L[ℝ] F i) (hL : ∀ x i, T (L' x) i = L i (S x i)) (h : ∀ i, (L i).IsFredholm) :
    L'.IsFredholm ∧ fredholmIndex L' = ∑ i, fredholmIndex (L i) := by
  obtain ⟨h1, h2⟩ := linIndex_pi (fun i => (L i : E i →ₗ[ℝ] F i)) fun i => Polyfold.IsFredholm.hasFiniteIndex (h i)
  have h3 := HasFiniteIndex.equiv S.toLinearEquiv
  have h4 := HasFiniteIndex.equiv T.symm.toLinearEquiv
  have e : (L' : E' →ₗ[ℝ] F') = (T.symm.toLinearEquiv : (∀ i, F i) →ₗ[ℝ] F') ∘ₗ (LinearMap.pi fun i => (L i : E i →ₗ[ℝ] F i) ∘ₗ LinearMap.proj i) ∘ₗ (S.toLinearEquiv : E' →ₗ[ℝ] ∀ i, E i) :=
    LinearMap.ext fun x => (T.symm_apply_eq.2 (funext fun i => (hL x i).symm)).symm
  have h5 : HasFiniteIndex (L' : E' →ₗ[ℝ] F') := e ▸ (h3.comp h1).comp h4
  refine ⟨?_, ?_⟩
  · have := h5.finite_ker
    have := h5.finite_coker
    refine isFredholm_of_banach _ h5.finite_ker ?_ h5.finite_coker
    have e' : (L'.range : Set F') = ⋂ i, (fun y => T y i) ⁻¹' ((L i).range : Set (F i)) := by
      ext y
      simp only [mem_iInter, mem_preimage, SetLike.mem_coe, LinearMap.mem_range]
      constructor
      · rintro ⟨x, rfl⟩ i
        exact ⟨S x i, (hL x i).symm⟩
      · intro hy
        choose x hx using hy
        refine ⟨S.symm x, T.injective (funext fun i => (hL _ i).trans ?_)⟩
        rw [S.apply_symm_apply]; exact hx i
    rw [e']
    exact isClosed_iInter fun i => (h i).isClosed_range.preimage ((continuous_apply i).comp T.continuous)
  · unfold fredholmIndex
    rw [e, linIndex_comp (h3.comp h1) h4, linIndex_comp h3 h1, linIndex_equiv, linIndex_equiv, h2]; ring

end Pi

namespace EndSystem.Partition

open NodedSurface EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] (𝒰 : W.Partition I) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ m : ℕ}
  {B : W.EndBundle F} {B' : ∀ i, (𝒰.sys i).EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : ∀ i, (𝒰.surf i).S → F →L[ℝ] E2 →L[ℝ] F}
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {C' : I → Type} [∀ i, NormedAddCommGroup (C' i)] [∀ i, NormedSpace ℝ (C' i)] [∀ i, FiniteDimensional ℝ (C' i)]

/-- The operator of the restriction. -/
lemma cr_restr (hP : ∀ i y, (B' i).P y = B.P (𝒰.val i y)) (hK : ∀ i y, (B' i).K y = B.K (𝒰.val i y)) (hA : ∀ i, ∀ y ∉ (𝒰.sys i).pts, A' i y = A (𝒰.val i y)) {h : X.S → F} (i : I) (y : (𝒰.surf i).S)
    (hh : 𝒰.val i y ∉ W.pts → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h (𝒰.val i y)) :
    (B' i).cr (A' i) (fun y => h (𝒰.val i y)) y = B.cr A h (𝒰.val i y) := by
  by_cases hy : y ∈ (𝒰.sys i).pts
  · rw [cr_pt _ _ hy, cr_pt _ _ ((pts_restr (𝒰.sat i)).1 hy)]
  · have hy' : 𝒰.val i y ∉ W.pts := fun h' => hy ((pts_restr (𝒰.sat i)).2 h')
    rw [cr_off _ _ hy, cr_off _ _ hy', hA i y hy, EndBundle.dbar, EndBundle.dbar, if_neg hy, if_neg hy', hP, hK, d_part (hh hy')]
    rfl

/-- **The operator is the direct sum of the operators on the parts.** The fields `Z` and `Z' i` with asymptotic constants may be chosen independently; they agree up to sections which decay. -/
theorem exists_split (hP : ∀ i y, (B' i).P y = B.P (𝒰.val i y)) (hK : ∀ i y, (B' i).K y = B.K (𝒰.val i y)) (hA : ∀ i, ∀ y ∉ (𝒰.sys i).pts, A' i y = A (𝒰.val i y))
    (hB : B.IsMatched) (hB' : ∀ i, (B' i).IsMatched) (hz : B.IsZeroOrder A) (hz' : ∀ i, (B' i).IsZeroOrder (A' i)) (Z : B.EndFields A C) (Z' : ∀ i, (B' i).EndFields (A' i) (C' i))
    (σ : C ≃ₗ[ℝ] ∀ i, C' i) (hℓ : 2 ≤ ℓ) (m : ℕ)
    (hr : ∀ z i, ∃ r ∈ (B' i).secs (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m, ∀ y ∉ (𝒰.sys i).pts, r y = Z.X z (𝒰.val i y) - (Z' i).X (σ z i) y) :
    ∃ (S : ((ScBanach.const C).prod (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m ≃L[ℝ] ∀ i, ((ScBanach.const (C' i)).prod (sec (hB' i) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m)
      (T : (B.sp ℓ hℓ) m ≃L[ℝ] ∀ i, ((B' i).sp ℓ hℓ) m), ∀ x i, T (Z.crFull hB hz hℓ m x) i = (Z' i).crFull (hB' i) (hz' i) hℓ m (S x i) := by
  classical
  have hℓ' : 2 ≤ ℓ + 1 := hℓ.trans (Nat.le_succ ℓ)
  -- the forms
  obtain ⟨T, hT⟩ : ∃ T : (B.sp ℓ hℓ) m ≃L[ℝ] ∀ i, ((B' i).sp ℓ hℓ) m, ∀ x i y, (B' i).ev hℓ m y (T x i) = B.ev hℓ m (𝒰.val i y) x := by
    obtain ⟨T, hT⟩ := CylEnd.exists_equiv (E := (B.sp ℓ hℓ) m) (E' := ∀ i, ((B' i).sp ℓ hℓ) m) (V := E2 →L[ℝ] F) (Y := Σ i, (𝒰.surf i).S)
      (fun q => B.ev hℓ m (𝒰.val q.1 q.2)) (fun q => (B' q.1).ev hℓ m q.2 ∘L ContinuousLinearMap.proj q.1)
      (fun x x' h => B.ev_inj fun y => by obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y; exact h ⟨i, y⟩)
      (fun x x' h => funext fun i => (B' i).ev_inj fun y => h ⟨i, y⟩)
      (fun x => by
        choose v hv using fun i => (B' i).exists_form (hℓ := hℓ) ((𝒰.mem_forms_iff hK).1 (B.ev_mem_forms x) i)
        exact ⟨v, fun q => hv q.1 q.2⟩)
      (fun x => by
        choose j hj using fun y : X.S => 𝒰.exists_val y
        choose y' hy' using hj
        obtain ⟨v, hv⟩ := B.exists_form (hℓ := hℓ) (m := m) (ξ := fun y => (B' (j y)).ev hℓ m (y' y) (x (j y))) ((𝒰.mem_forms_iff hK).2 fun i => by
          convert (B' i).ev_mem_forms (x i) using 2 with y
          exact 𝒰.val_congr (fun i y => (B' i).ev hℓ m y (x i)) (hy' (𝒰.val i y)))
        exact ⟨v, fun q => (hv _).trans (𝒰.val_congr (fun i y => (B' i).ev hℓ m y (x i)) (hy' (𝒰.val q.1 q.2)))⟩)
    exact ⟨T, fun x i y => hT x ⟨i, y⟩⟩
  -- the sections with the constants
  let Y := Option (Σ i, {y : (𝒰.surf i).S // y ∉ (𝒰.sys i).pts})
  let f : Y → (C × (sec hB (ℓ + 1) hℓ') m) →L[ℝ] (∀ i, C' i) × F := fun o => ContinuousLinearMap.prod (LinearMap.toContinuousLinearMap (σ : C →ₗ[ℝ] ∀ i, C' i) ∘L ContinuousLinearMap.fst ℝ _ _)
    (o.elim 0 fun q => (sev hB hℓ' m (𝒰.val q.1 q.2.1) ∘L ContinuousLinearMap.snd ℝ _ _ + LinearMap.toContinuousLinearMap (LinearMap.proj (𝒰.val q.1 q.2.1) ∘ₗ Z.X) ∘L ContinuousLinearMap.fst ℝ _ _))
  let g : Y → (∀ i, C' i × (sec (hB' i) (ℓ + 1) hℓ') m) →L[ℝ] (∀ i, C' i) × F := fun o => ContinuousLinearMap.prod (ContinuousLinearMap.pi fun i => ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.proj i)
    (o.elim 0 fun q => (sev (hB' q.1) hℓ' m q.2.1 ∘L ContinuousLinearMap.snd ℝ _ _ + LinearMap.toContinuousLinearMap (LinearMap.proj q.2.1 ∘ₗ (Z' q.1).X) ∘L ContinuousLinearMap.fst ℝ _ _) ∘L ContinuousLinearMap.proj q.1)
  have f0 : ∀ o x, (f o x).1 = σ x.1 := fun _ _ => rfl
  have g0 : ∀ o x, (g o x).1 = fun i => (x i).1 := fun _ _ => rfl
  have f1 : ∀ i y (hy : y ∉ (𝒰.sys i).pts) x, (f (some ⟨i, y, hy⟩) x).2 = sev hB hℓ' m (𝒰.val i y) x.2 + Z.X x.1 (𝒰.val i y) := fun _ _ _ _ => rfl
  have g1 : ∀ i y (hy : y ∉ (𝒰.sys i).pts) x, (g (some ⟨i, y, hy⟩) x).2 = sev (hB' i) hℓ' m y (x i).2 + (Z' i).X (x i).1 y := fun _ _ _ _ => rfl
  have ext' : ∀ {p q : (∀ i, C' i) × F}, p.1 = q.1 → p.2 = q.2 → p = q := fun h h' => Prod.ext h h'
  have hmem : ∀ x : (sec hB (ℓ + 1) hℓ') m, ∀ i, (fun y => sev hB hℓ' m (𝒰.val i y) x) ∈ (B' i).secs (ℓ + 1) hℓ' m := fun x i => (𝒰.mem_secs_iff hP).1 (sev_mem hB x) i
  obtain ⟨S, hS⟩ := CylEnd.exists_equiv f g (fun x x' h => by
      have h1 : x.1 = x'.1 := σ.injective (congrArg Prod.fst (h none))
      refine Prod.ext h1 (sev_inj hB fun y => congrFun (EndSystem.maps_eq_of_off (sev_mem hB x.2).1 (sev_mem hB x'.2).1 fun y hy => ?_) y)
      obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y
      have h2 := congrArg Prod.snd (h (some ⟨i, y, fun h' => hy ((pts_restr (𝒰.sat i)).1 h')⟩))
      rw [f1, f1, h1] at h2
      exact add_right_cancel h2) (fun x x' h => by
      have h1 : ∀ i, (x i).1 = (x' i).1 := fun i => congrFun (congrArg (fun q : (∀ i, C' i) × F => q.1) (h none)) i
      refine funext fun i => Prod.ext (h1 i) (sev_inj (hB' i) fun y => congrFun (EndSystem.maps_eq_of_off (sev_mem (hB' i) (x i).2).1 (sev_mem (hB' i) (x' i).2).1 fun y hy => ?_) y)
      have h2 := congrArg Prod.snd (h (some ⟨i, y, hy⟩))
      rw [g1, g1, h1] at h2
      exact add_right_cancel h2) (fun x => by
      choose r hr1 hr2 using hr x.1
      choose w hw using fun i => exists_sec (hB' i) (Submodule.add_mem _ (hmem x.2 i) (hr1 i))
      refine ⟨fun i => (σ x.1 i, w i), fun o => ?_⟩
      rcases o with - | ⟨i, y, hy⟩
      · rfl
      · refine ext' rfl ?_
        have h1 : sev (hB' i) hℓ' m y (w i) = sev hB hℓ' m (𝒰.val i y) x.2 + (Z.X x.1 (𝒰.val i y) - (Z' i).X (σ x.1 i) y) := (hw i y).trans (congrArg (sev hB hℓ' m (𝒰.val i y) x.2 + ·) (hr2 i y hy))
        refine (congrArg (· + (Z' i).X (σ x.1 i) y) h1).trans ?_
        rw [f1]; abel) fun x => by
      choose r hr1 hr2 using hr (σ.symm fun i => (x i).1)
      choose j hj using fun y : X.S => 𝒰.exists_val y
      choose y' hy' using hj
      obtain ⟨w, hw⟩ := exists_sec hB (m := m) (h := fun y => sev (hB' (j y)) hℓ' m (y' y) (x (j y)).2 - r (j y) (y' y)) ((𝒰.mem_secs_iff hP).2 fun i => by
        convert Submodule.sub_mem _ (sev_mem (hB' i) (x i).2) (hr1 i) using 1
        funext y
        exact 𝒰.val_congr (fun i y => sev (hB' i) hℓ' m y (x i).2 - r i y) (hy' (𝒰.val i y)))
      refine ⟨(σ.symm fun i => (x i).1, w), fun o => ?_⟩
      rcases o with - | ⟨i, y, hy⟩
      · exact ext' (σ.apply_symm_apply _) rfl
      · refine ext' (σ.apply_symm_apply _) ?_
        have h1 : sev hB hℓ' m (𝒰.val i y) w = sev (hB' i) hℓ' m y (x i).2 - r i y :=
          (hw _).trans (𝒰.val_congr (fun i y => sev (hB' i) hℓ' m y (x i).2 - r i y) (hy' (𝒰.val i y)))
        refine (congrArg (· + Z.X (σ.symm fun i => (x i).1) (𝒰.val i y)) h1).trans ?_
        rw [g1, hr2 i y hy, σ.apply_symm_apply]; abel
  have hS2 : ∀ x i, (S x i).1 = σ x.1 i := fun x i => congrFun (congrArg Prod.fst (hS x none)) i
  have hS3 : ∀ x i, ∀ y ∉ (𝒰.sys i).pts, sev (hB' i) hℓ' m y (S x i).2 + (Z' i).X (S x i).1 y = sev hB hℓ' m (𝒰.val i y) x.2 + Z.X x.1 (𝒰.val i y) := fun x i y hy =>
    congrArg Prod.snd (hS x (some ⟨i, y, hy⟩))
  refine ⟨S, T, fun x i => (B' i).ev_inj fun y => ?_⟩
  refine ((hT _ i y).trans (Z.crFull_ev hB hz hℓ m x.1 x.2 _)).trans (Eq.trans ?_ ((Z' i).crFull_ev (hB' i) (hz' i) hℓ m (S x i).1 (S x i).2 y).symm)
  refine (𝒰.cr_restr hP hK hA i y fun hy => (mdiff_of_maps (by omega) (sev_mem hB x.2).1 hy).add ((Z.smooth x.1 _ hy).mdifferentiableAt (by simp))).symm.trans ?_
  by_cases hy : y ∈ (𝒰.sys i).pts
  · rw [cr_pt _ _ hy, cr_pt _ _ hy]
  · have h1 : (fun y => sev (hB' i) hℓ' m y (S x i).2 + (Z' i).X (S x i).1 y) =ᶠ[𝓝 y] fun y => sev hB hℓ' m (𝒰.val i y) x.2 + Z.X x.1 (𝒰.val i y) :=
      (EndSystem.eventually_notMem hy).mono fun z hz => hS3 x i z hz
    have h2 := h1.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, F))
    have h3 : (𝒰.surf i).d (fun y => sev (hB' i) hℓ' m y (S x i).2 + (Z' i).X (S x i).1 y) y = (𝒰.surf i).d (fun y => sev hB hℓ' m (𝒰.val i y) x.2 + Z.X x.1 (𝒰.val i y)) y := h2
    rw [cr_off _ _ hy, cr_off _ _ hy, EndBundle.dbar, EndBundle.dbar, if_neg hy, if_neg hy]
    exact congrArg₂ (fun (D : E2 →L[ℝ] F) v => (1 / 2 : ℝ) • ((B' i).P y ∘L D + (B' i).K y ∘L D ∘L (𝒰.surf i).j.J y) + A' i y v) h3.symm (hS3 x i y hy).symm

/-- **The index is additive** over the parts of the surface. -/
theorem index_crFull (hP : ∀ i y, (B' i).P y = B.P (𝒰.val i y)) (hK : ∀ i y, (B' i).K y = B.K (𝒰.val i y)) (hA : ∀ i, ∀ y ∉ (𝒰.sys i).pts, A' i y = A (𝒰.val i y))
    (hB : B.IsMatched) (hB' : ∀ i, (B' i).IsMatched) (hz : B.IsZeroOrder A) (hz' : ∀ i, (B' i).IsZeroOrder (A' i)) (Z : B.EndFields A C) (Z' : ∀ i, (B' i).EndFields (A' i) (C' i))
    (σ : C ≃ₗ[ℝ] ∀ i, C' i) (hℓ : 2 ≤ ℓ) (m : ℕ)
    (hr : ∀ z i, ∃ r ∈ (B' i).secs (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m, ∀ y ∉ (𝒰.sys i).pts, r y = Z.X z (𝒰.val i y) - (Z' i).X (σ z i) y)
    (hF : ∀ i, ((Z' i).crFull (hB' i) (hz' i) hℓ m).IsFredholm) :
    (Z.crFull hB hz hℓ m).IsFredholm ∧ fredholmIndex (Z.crFull hB hz hℓ m) = ∑ i, fredholmIndex ((Z' i).crFull (hB' i) (hz' i) hℓ m) := by
  obtain ⟨S, T, h⟩ := 𝒰.exists_split hP hK hA hB hB' hz hz' Z Z' σ hℓ m hr
  exact index_pi S T _ h hF

end EndSystem.Partition

end SFT
