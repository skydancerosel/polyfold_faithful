import SFT.Orientation.UnionMap
import SFT.Orientation.SurfaceIso
import SFT.Orientation.ComplexSum
import SFT.Building.IndexAddSum

/-!
# The orientation of an operator on a surface with several open and closed parts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (coherent orientations: the orientation of a disjoint union is the product of the orientations); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3.

The surface `X` is the union of disjoint open and closed parts, and no nodal pair has its points in different parts.

* `EndSystem.Partition.IsSplit`: the bundles and the terms of order zero on the parts are the restrictions of those on `X`.
* `IsSplit.secS`, `IsSplit.formS`: the sections and the forms on `X` are the families of sections and forms on the parts; `IsSplit.crF_split`: the operator is the direct sum.
* `Orientation.sumRay_cplxOr`: the sum of the complex orientations.
* `IsSplit.partFrame`, `IsSplit.partFrames`, `IsSplit.partCuts`: the restrictions of the frames and of the cut-off functions.
* `IsSplit.unionData`: for two parts, the exchanges at the punctures of the parts give the exchanges at the punctures of `X`.
* **`IsSurfOr.union`**: for two parts, the orientation of the operator on `X`, first the ends of the first part and then those of the second one, is the sum of the orientations. **`IsSurfOr.union_perm`**: any order of the ends.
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

namespace SFT

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame SFT.Orientation

section Pre

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} {JE' : E' →L[ℝ] E'} {JF' : F' →L[ℝ] F'} {T : FredholmOp E F} {S : FredholmOp E' F'}

theorem Orientation.isCompactOperator_prodJ (hc : IsCompactOperator (T.1 ∘L JE - JF ∘L T.1)) (hc' : IsCompactOperator (S.1 ∘L JE' - JF' ∘L S.1)) : IsCompactOperator ((prodOp T S).1 ∘L JE.prodMap JE' - JF.prodMap JF' ∘L (prodOp T S).1) := by
  have e : (prodOp T S).1 ∘L JE.prodMap JE' - JF.prodMap JF' ∘L (prodOp T S).1 = .inl ℝ F F' ∘L ((T.1 ∘L JE - JF ∘L T.1) ∘L .fst ℝ E E') + .inr ℝ F F' ∘L ((S.1 ∘L JE' - JF' ∘L S.1) ∘L .snd ℝ E E') :=
    ContinuousLinearMap.ext fun v => Prod.ext (add_zero (T.1 (JE v.1) - JF (T.1 v.1))).symm (zero_add (S.1 (JE' v.2) - JF' (S.1 v.2))).symm
  rw [e]
  exact ((hc.comp_clm (.fst ℝ E E')).clm_comp (.inl ℝ F F')).add ((hc'.comp_clm (.snd ℝ E E')).clm_comp (.inr ℝ F F'))

/-- **The sum of the complex orientations** of operators which are complex linear up to compact operators. -/
theorem Orientation.sumRay_cplxOr (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hJE' : ∀ v, JE' (JE' v) = -v) (hJF' : ∀ v, JF' (JF' v) = -v) (hc : IsCompactOperator (T.1 ∘L JE - JF ∘L T.1)) (hc' : IsCompactOperator (S.1 ∘L JE' - JF' ∘L S.1)) :
    sumRay (cplxOr hJE hJF hc) (cplxOr hJE' hJF' hc') = cplxOr (prodJ_sq' hJE hJE') (prodJ_sq' hJF hJF') (isCompactOperator_prodJ hc hc') := by
  obtain ⟨R, h1, h2⟩ := exists_cplx hJE hJF hc
  obtain ⟨R', h1', h2'⟩ := exists_cplx hJE' hJF' hc'
  rw [← cplxOr_eq hJE hJF hc h1 h2, ← cplxOr_eq hJE' hJF' hc' h1' h2', ← tr_sum h2 h2' (Cpt.sum h2 h2'), sumRay_cxOr]
  exact cplxOr_eq _ _ _ (prodOp_J h1 h1') _

/-- A pair as a family over `Bool`. -/
def boolE (M : Bool → Type*) [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)] : (M true × M false) ≃L[ℝ] ∀ i, M i :=
  .equivOfInverse (.pi fun i => match i with | true => .fst ℝ _ _ | false => .snd ℝ _ _) ((ContinuousLinearMap.proj true).prod (.proj false)) (fun _ => rfl) fun v => funext fun i => by cases i <;> rfl

end Pre

variable {X : NodedSurface} {W : EndSystem X} {I : Type} {𝒰 : W.Partition I} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ m : ℕ}
  {B : W.EndBundle F} {B' : ∀ i, (𝒰.sys i).EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : ∀ i, (𝒰.surf i).S → F →L[ℝ] E2 →L[ℝ] F}

namespace EndSystem.Partition

variable (𝒰 B B' A A') in
/-- **The bundles and the terms on the parts are the restrictions.** -/
structure IsSplit : Prop where
  P : ∀ i y, (B' i).P y = B.P (𝒰.val i y)
  K : ∀ i y, (B' i).K y = B.K (𝒰.val i y)
  A : ∀ i, ∀ y ∉ (𝒰.sys i).pts, A' i y = A (𝒰.val i y)

namespace IsSplit

variable (a : IsSplit 𝒰 B B' A A') (hB : B.IsMatched) (hB' : ∀ i, (B' i).IsMatched) (hℓ : 2 ≤ ℓ)

/-! ## 1. The sections, the forms and the operator -/

section Spaces

variable [Fintype I]

include a in
theorem exists_secS (m : ℕ) : ∃ S : (∀ i, (sec (hB' i) ℓ hℓ) m) ≃L[ℝ] (sec hB ℓ hℓ) m, ∀ v i y, sev hB hℓ m (𝒰.val i y) (S v) = sev (hB' i) hℓ m y (v i) := by
  classical
  obtain ⟨S, hS⟩ := CylEnd.exists_equiv (E := ∀ i, (sec (hB' i) ℓ hℓ) m) (E' := (sec hB ℓ hℓ) m) (V := F) (Y := Σ i, (𝒰.surf i).S)
    (fun q => sev (hB' q.1) hℓ m q.2 ∘L ContinuousLinearMap.proj q.1) (fun q => sev hB hℓ m (𝒰.val q.1 q.2))
    (fun x x' h => funext fun i => sev_inj (hB' i) fun y => h ⟨i, y⟩)
    (fun x x' h => sev_inj hB fun y => by obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y; exact h ⟨i, y⟩)
    (fun x => by
      choose j hj using fun y : X.S => 𝒰.exists_val y
      choose y' hy' using hj
      obtain ⟨v, hv⟩ := exists_sec hB (hℓ := hℓ) (m := m) (h := fun y => sev (hB' (j y)) hℓ m (y' y) (x (j y))) ((𝒰.mem_secs_iff a.P).2 fun i => by
        convert sev_mem (hB' i) (x i) using 2 with y
        exact 𝒰.val_congr (fun i y => sev (hB' i) hℓ m y (x i)) (hy' (𝒰.val i y)))
      exact ⟨v, fun q => (hv _).trans (𝒰.val_congr (fun i y => sev (hB' i) hℓ m y (x i)) (hy' (𝒰.val q.1 q.2)))⟩)
    (fun x => by
      choose v hv using fun i => exists_sec (hB' i) ((𝒰.mem_secs_iff a.P).1 (sev_mem hB x) i)
      exact ⟨v, fun q => hv q.1 q.2⟩)
  exact ⟨S, fun v i y => hS v ⟨i, y⟩⟩

/-- **The sections on the parts give the sections on `X`.** -/
def secS (m : ℕ) : (∀ i, (sec (hB' i) ℓ hℓ) m) ≃L[ℝ] (sec hB ℓ hℓ) m := (a.exists_secS hB hB' hℓ m).choose

lemma secS_apply (v : ∀ i, (sec (hB' i) ℓ hℓ) m) (i : I) (y : (𝒰.surf i).S) : sev hB hℓ m (𝒰.val i y) (a.secS hB hB' hℓ m v) = sev (hB' i) hℓ m y (v i) := (a.exists_secS hB hB' hℓ m).choose_spec v i y

include a in
theorem exists_formS (m : ℕ) : ∃ T : (∀ i, ((B' i).sp ℓ hℓ) m) ≃L[ℝ] (B.sp ℓ hℓ) m, ∀ v i y, B.ev hℓ m (𝒰.val i y) (T v) = (B' i).ev hℓ m y (v i) := by
  classical
  obtain ⟨S, hS⟩ := CylEnd.exists_equiv (E := ∀ i, ((B' i).sp ℓ hℓ) m) (E' := (B.sp ℓ hℓ) m) (V := E2 →L[ℝ] F) (Y := Σ i, (𝒰.surf i).S)
    (fun q => (B' q.1).ev hℓ m q.2 ∘L ContinuousLinearMap.proj q.1) (fun q => B.ev hℓ m (𝒰.val q.1 q.2))
    (fun x x' h => funext fun i => (B' i).ev_inj fun y => h ⟨i, y⟩)
    (fun x x' h => B.ev_inj fun y => by obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y; exact h ⟨i, y⟩)
    (fun x => by
      choose j hj using fun y : X.S => 𝒰.exists_val y
      choose y' hy' using hj
      obtain ⟨v, hv⟩ := B.exists_form (hℓ := hℓ) (m := m) (ξ := fun y => (B' (j y)).ev hℓ m (y' y) (x (j y))) ((𝒰.mem_forms_iff a.K).2 fun i => by
        convert (B' i).ev_mem_forms (x i) using 2 with y
        exact 𝒰.val_congr (fun i y => (B' i).ev hℓ m y (x i)) (hy' (𝒰.val i y)))
      exact ⟨v, fun q => (hv _).trans (𝒰.val_congr (fun i y => (B' i).ev hℓ m y (x i)) (hy' (𝒰.val q.1 q.2)))⟩)
    (fun x => by
      choose v hv using fun i => (B' i).exists_form (hℓ := hℓ) ((𝒰.mem_forms_iff a.K).1 (B.ev_mem_forms x) i)
      exact ⟨v, fun q => hv q.1 q.2⟩)
  exact ⟨S, fun v i y => hS v ⟨i, y⟩⟩

/-- **The forms on the parts give the forms on `X`.** -/
def formS (m : ℕ) : (∀ i, ((B' i).sp ℓ hℓ) m) ≃L[ℝ] (B.sp ℓ hℓ) m := (a.exists_formS hℓ m).choose

lemma formS_apply (v : ∀ i, ((B' i).sp ℓ hℓ) m) (i : I) (y : (𝒰.surf i).S) : B.ev hℓ m (𝒰.val i y) (a.formS hℓ m v) = (B' i).ev hℓ m y (v i) := (a.exists_formS hℓ m).choose_spec v i y

/-- **The operator is the direct sum of the operators on the parts.** -/
theorem crF_split (hA : B.IsZeroOrder A) (hA' : ∀ i, (B' i).IsZeroOrder (A' i)) (hE) (hE' : ∀ i, ∀ x ∈ (𝒰.sys i).pts, ∃ U, x ∈ U ∧ HasFrame (B' i) (A' i) U) (v : ∀ i, (sec (hB' i) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) :
    (crF m hB hℓ hA hE).1 (a.secS hB hB' (hℓ.trans (Nat.le_succ ℓ)) m v) = a.formS hℓ m fun i => (crF m (hB' i) hℓ (hA' i) (hE' i)).1 (v i) := B.ev_inj fun y => by
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y
  rw [formS_apply, crF_apply, crF_apply, ← 𝒰.cr_restr a.P a.K a.A i y fun hy => mdiff_of_maps (by omega) (sev_mem hB _).1 hy]
  simp only [secS_apply]

end Spaces

/-! ## 2. Frames and cut-off functions on one part -/

section One

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {i : I}

include a in
/-- The operator of order zero in a frame on the part. -/
lemma zoOf_part {φ : OpenPartialHomeomorph X.S ℂ} {x : (𝒰.surf i).S} (hφ : X.IsHolChart φ (𝒰.val i x)) {Λ : X.S → V →L[ℝ] F} {Λ' : X.S → F →L[ℝ] V} {y : (𝒰.surf i).S} (hy : y ∉ (𝒰.sys i).pts) (hs : 𝒰.val i y ∈ φ.source)
    (hΛ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] F) Λ (𝒰.val i y)) :
    zoOf (B' i) (A' i) (down (𝒰.closed i) φ x) (fun y => Λ (𝒰.val i y)) (fun y => Λ' (𝒰.val i y)) y = zoOf B A φ Λ Λ' (𝒰.val i y) := by
  rw [zoOf, zoOf, d_part hΛ, ds_down hφ (mem_down_source.2 hs), a.A i y hy, a.P, a.K]; rfl

variable (Φ : B.Frame V A) {x : (𝒰.surf i).S} (hx : 𝒰.val i x = Φ.x) (hW : x ∈ (𝒰.sys i).pts) (hU : Φ.x ∈ Φ.U)

/-- **The frame on the part.** -/
def partFrame : (B' i).Frame V (A' i) where
  φ := down (𝒰.closed i) Φ.φ x
  x := x
  hφ := isHolChart_down (by have h := Φ.hφ; rw [← hx] at h; exact h)
  U := 𝒰.val i ⁻¹' Φ.U
  isOpen := Φ.isOpen.preimage continuous_pval
  sub y hy := mem_down_source.2 (Φ.sub hy)
  pt y hy h := pval_injective ((Φ.pt _ hy ((pts_restr (𝒰.sat i)).1 h)).trans hx.symm)
  off := Or.inl hW
  J₀ := Φ.J₀
  S := Φ.S
  symm := Φ.symm
  smooth_S := Φ.smooth_S
  gap k μ hμ := by change μ ∉ Ioo (-W.w k (𝒰.val i x)) 0; rw [hx]; exact Φ.gap k μ hμ
  Λ y := Φ.Λ (𝒰.val i y)
  Λ' y := Φ.Λ' (𝒰.val i y)
  smooth y hy h := (Φ.smooth _ hy fun h' => h ((pts_restr (𝒰.sat i)).2 h')).comp y (contMDiff_pval y)
  smooth' y hy h := (Φ.smooth' _ hy fun h' => h ((pts_restr (𝒰.sat i)).2 h')).comp y (contMDiff_pval y)
  bdd _ := by
    obtain ⟨s, hs⟩ := exists_polar_down (hU := 𝒰.closed i) (x := x) (φ := Φ.φ) (by have h := Φ.hφ; rw [← hx] at h; exact h)
    exact (Φ.bdd (hx ▸ (pts_restr (𝒰.sat i)).1 hW)).congr (s₁ := s) fun p hp => congrArg Φ.Λ (hs p hp).2.symm
  bdd' _ := by
    obtain ⟨s, hs⟩ := exists_polar_down (hU := 𝒰.closed i) (x := x) (φ := Φ.φ) (by have h := Φ.hφ; rw [← hx] at h; exact h)
    exact (Φ.bdd' (hx ▸ (pts_restr (𝒰.sat i)).1 hW)).congr (s₁ := s) fun p hp => congrArg Φ.Λ' (hs p hp).2.symm
  inv y hy h := Φ.inv _ hy fun h' => h ((pts_restr (𝒰.sat i)).2 h')
  proj y hy h v := by rw [a.P]; exact Φ.proj _ hy (fun h' => h ((pts_restr (𝒰.sat i)).2 h')) v
  cplx y hy h v := by rw [a.K]; exact Φ.cplx _ hy (fun h' => h ((pts_restr (𝒰.sat i)).2 h')) v
  rest _ k m := by
    have hφ : X.IsHolChart Φ.φ (𝒰.val i x) := by have h := Φ.hφ; rw [← hx] at h; exact h
    obtain ⟨s, hs⟩ := exists_polar_down (hU := 𝒰.closed i) hφ
    obtain ⟨s', hs'⟩ := Φ.exists_ge (Φ.isOpen.mem_nhds hU)
    change P1WiEnd k (W.w m (𝒰.val i x)) _
    rw [hx]
    refine (Φ.rest (hx ▸ (pts_restr (𝒰.sat i)).1 hW) k m).congr (s₁ := max s s') fun p hp => ?_
    obtain ⟨-, h1, h2⟩ := hs' p ((le_max_right _ _).trans hp)
    obtain ⟨-, h3⟩ := hs p ((le_max_left _ _).trans hp)
    rw [← h3] at h1 h2 ⊢
    rw [a.zoOf_part hφ (fun h => h2 ((pts_restr (𝒰.sat i)).1 h)) (Φ.sub h1) ((Φ.smooth _ h1 h2).mdifferentiableAt (by simp))]

/-- A cut-off function on the part. -/
def partCut (i : I) {U : Set X.S} (χ : W.Cut U) : (𝒰.sys i).Cut (𝒰.val i ⁻¹' U) where
  χ y := χ.χ (𝒰.val i y)
  smooth := χ.smooth.comp contMDiff_pval
  supp := (tsupport_comp_subset_preimage χ.χ continuous_pval).trans (preimage_mono χ.supp)
  near _ hx := continuous_pval.continuousAt.eventually (χ.near _ ((pts_restr (𝒰.sat i)).1 hx))

lemma tsupport_partCut {U : Set X.S} (χ : W.Cut U) : tsupport (partCut (𝒰 := 𝒰) i χ).χ ⊆ 𝒰.val i ⁻¹' tsupport χ.χ := tsupport_comp_subset_preimage χ.χ continuous_pval

lemma target_down {φ : OpenPartialHomeomorph X.S ℂ} {x : (𝒰.surf i).S} {w : ℂ} (hw : w ∈ (down (𝒰.closed i) φ x).target) : w ∈ φ.target := by
  have h1 := (down (𝒰.closed i) φ x).map_target hw
  have h2 := (down (𝒰.closed i) φ x).right_inv hw
  rw [down_apply] at h2
  exact h2 ▸ φ.map_source (mem_down_source.1 h1)

lemma mem_target_down {φ : OpenPartialHomeomorph X.S ℂ} {x : (𝒰.surf i).S} {w : ℂ} (hw : w ∈ φ.target) (h : φ.symm w ∈ 𝒰.U i) : w ∈ (down (𝒰.closed i) φ x).target := by
  obtain ⟨y, hy⟩ := exists_pval (hU := 𝒰.closed i) h
  have h1 : y ∈ (down (𝒰.closed i) φ x).source := mem_down_source.2 (hy ▸ φ.map_target hw)
  have h2 : down (𝒰.closed i) φ x y = w := by rw [down_apply, hy, φ.right_inv hw]
  exact h2 ▸ (down (𝒰.closed i) φ x).map_source h1

lemma cyl_down {φ : OpenPartialHomeomorph X.S ℂ} {x : (𝒰.surf i).S} {C : Set X.S} {p : ℝ × ℝ} (hp : p ∈ EndBundle.cyl (𝒰.surf i) (down (𝒰.closed i) φ x) (𝒰.val i ⁻¹' C)) : p ∈ EndBundle.cyl X φ C ∧ 𝒰.val i ((𝒰.surf i).polar (down (𝒰.closed i) φ x) p) = X.polar φ p := by
  have h1 : 𝒰.val i ((𝒰.surf i).polar (down (𝒰.closed i) φ x) p) = X.polar φ p := down_symm hp.1
  exact ⟨⟨target_down hp.1, h1 ▸ hp.2⟩, h1⟩

lemma cyl_up {φ : OpenPartialHomeomorph X.S ℂ} {x : (𝒰.surf i).S} {C : Set X.S} (hC : C ⊆ 𝒰.U i) {p : ℝ × ℝ} (hp : p ∈ EndBundle.cyl X φ C) : p ∈ EndBundle.cyl (𝒰.surf i) (down (𝒰.closed i) φ x) (𝒰.val i ⁻¹' C) := by
  have h0 : expPolar p ∈ (down (𝒰.closed i) φ x).target := mem_target_down hp.1 (hC hp.2)
  refine ⟨h0, ?_⟩
  have h1 : 𝒰.val i ((𝒰.surf i).polar (down (𝒰.closed i) φ x) p) = X.polar φ p := down_symm h0
  exact mem_preimage.2 (h1.symm ▸ hp.2)

/-- **The cut-off functions at the puncture**, on the part. -/
def partEndCut (C : Φ.EndCut) : (a.partFrame Φ hx hW hU).EndCut where
  χ := partCut i C.χ
  c y := C.c (𝒰.val i y)
  smooth_c := C.smooth_c.comp contMDiff_pval
  near_c x hx := continuous_pval.continuousAt.eventually (C.near_c _ ((pts_restr (𝒰.sat i)).1 hx))
  sq y := C.sq _
  off y hy := by
    refine C.off _ fun h => hy ?_
    have h2 := (isOpenEmbedding_pval (hU := 𝒰.closed i)).isOpenMap.preimage_closure_subset_closure_preimage (s := support C.χ.χ)
    exact h2 h
  at_x := by change C.c (𝒰.val i x) = 0; rw [hx]; exact C.at_x
  ge p hp := C.ge p (cyl_down (x := x) ⟨hp.1, tsupport_partCut C.χ hp.2⟩).1

variable {Φ hx hW hU} (hi : Φ.U ⊆ 𝒰.U i) {C : Φ.EndCut} (M : Φ.EndMaps C hB hℓ m) (M' : (a.partFrame Φ hx hW hU).EndMaps (a.partEndCut Φ hx hW hU C) (hB' i) hℓ m)

lemma wt_eq (m : ℕ) : (𝒰.sys i).w m (a.partFrame Φ hx hW hU).x = W.w m Φ.x := congrArg (W.w m) hx

include hi in
lemma cc_part (p : ℝ × ℝ) : (a.partEndCut Φ hx hW hU C).cc p = C.cc p := by
  by_cases hp : p ∈ EndBundle.cyl X Φ.φ Φ.U
  · have hp' : p ∈ EndBundle.cyl (𝒰.surf i) (a.partFrame Φ hx hW hU).φ (a.partFrame Φ hx hW hU).U := cyl_up (x := x) hi hp
    rw [C.cc_mem hp, (a.partEndCut Φ hx hW hU C).cc_mem hp']
    exact congrArg C.c (cyl_down (x := x) hp').2
  · have hp' : p ∉ EndBundle.cyl (𝒰.surf i) (a.partFrame Φ hx hW hU).φ (a.partFrame Φ hx hW hU).U := fun h' => hp (cyl_down (x := x) h').1
    rw [EndCut.cc, EndCut.cc, if_neg hp, if_neg hp']

lemma push_part {k : ℕ} (hk : 2 ≤ k) (u : Mdl.Sp V k ((𝒰.sys i).w_pos m (a.partFrame Φ hx hW hU).x).le) (y : (𝒰.surf i).S) :
    Φ.push C.χ.χ hk (mapE hk (.refl ℝ V) (a.wt_eq m) ((𝒰.sys i).w_pos m _).le (W.w_pos m Φ.x).le u) (𝒰.val i y) = (a.partFrame Φ hx hW hU).push (a.partEndCut Φ hx hW hU C).χ.χ hk u y := by
  rw [push, push, pval_mapE]; rfl

omit [FiniteDimensional ℝ F] in
lemma off_part {j : I} (hj : j ≠ i) (hi : Φ.U ⊆ 𝒰.U i) (y : (𝒰.surf j).S) : 𝒰.val j y ∉ Φ.U := fun h => hj ((𝒰.cover (𝒰.val j y)).unique (pval_mem y) (hi h))

variable [Fintype I] [DecidableEq I]

include hi in
/-- **The exchange at a puncture of the part**, on the sections. -/
theorem secs_part (v : ∀ i, (sec (hB' i) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (u) :
    M.spliceS.equiv (a.secS hB hB' (hℓ.trans (Nat.le_succ ℓ)) m v, mapE (two_le' hℓ m) (.refl ℝ V) (a.wt_eq m) ((𝒰.sys i).w_pos m _).le (W.w_pos m Φ.x).le u) =
      (a.secS hB hB' (hℓ.trans (Nat.le_succ ℓ)) m (update v i (M'.spliceS.equiv (v i, u)).1), mapE (two_le' hℓ m) (.refl ℝ V) (a.wt_eq m) ((𝒰.sys i).w_pos m _).le (W.w_pos m Φ.x).le (M'.spliceS.equiv (v i, u)).2) := by
  have hk := two_le' hℓ m
  refine Prod.ext (sev_inj hB fun y => ?_) (Mdl.val_injective hk fun p => ?_)
  · obtain ⟨j, y, rfl⟩ := 𝒰.exists_val y
    change sev hB _ m _ (M.cS (a.secS hB hB' _ m v) - M.eS (mapE hk (.refl ℝ V) (a.wt_eq m) ((𝒰.sys i).w_pos m _).le (W.w_pos m Φ.x).le u)) = _
    rw [secS_apply, map_sub, M.cS_apply, M.eS_apply, secS_apply]
    by_cases hj : j = i
    · subst hj
      rw [update_self, a.push_part hk]
      change _ = sev (hB' j) _ m y (M'.cS (v j) - M'.eS u)
      rw [map_sub, M'.cS_apply, M'.eS_apply]; rfl
    · have h1 : 𝒰.val j y ∉ tsupport C.χ.χ := fun h => off_part hj hi y (C.χ.supp h)
      rw [update_of_ne hj, Φ.push_off C.χ hk _ h1, C.off _ h1, one_smul, sub_zero]
  · change Mdl.val hk (M.rS (a.secS hB hB' _ m v) + M.kS (mapE hk (.refl ℝ V) _ _ _ u)) p = Mdl.val hk (mapE hk (.refl ℝ V) _ _ _ (M'.rS (v i) + M'.kS u)) p
    have a1 : Mdl.val hk (M'.rS (v i) + M'.kS u) p = Mdl.val hk (M'.rS (v i)) p + Mdl.val hk (M'.kS u) p := map_add (Mdl.valL hk p) _ _
    have a2 : Mdl.val hk (M.rS (a.secS hB hB' (hℓ.trans (Nat.le_succ ℓ)) m v) + M.kS (mapE hk (.refl ℝ V) (a.wt_eq m) ((𝒰.sys i).w_pos m _).le (W.w_pos m Φ.x).le u)) p =
      Mdl.val hk (M.rS (a.secS hB hB' _ m v)) p + Mdl.val hk (M.kS (mapE hk (.refl ℝ V) (a.wt_eq m) ((𝒰.sys i).w_pos m _).le (W.w_pos m Φ.x).le u)) p := map_add (Mdl.valL hk p) _ _
    rw [val_mapE, a1, a2, M.rS_apply, M.kS_apply, M'.rS_apply, M'.kS_apply, val_mapE, a.cc_part hi]
    congr 1
    have z1 : ∀ y ∉ Φ.U, C.χ.χ y • Φ.Λ' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (a.secS hB hB' (hℓ.trans (Nat.le_succ ℓ)) m v)) = 0 := fun y hy => by rw [C.chi_zero fun h => hy (C.χ.supp h), zero_smul]
    by_cases hp : p ∈ EndBundle.cyl X Φ.φ Φ.U
    · have hp' : p ∈ EndBundle.cyl (𝒰.surf i) (a.partFrame Φ hx hW hU).φ (a.partFrame Φ hx hW hU).U := cyl_up (x := x) hi hp
      rw [Φ.rd_mem hp, (a.partFrame Φ hx hW hU).rd_mem hp', ← (cyl_down (x := x) hp').2, secS_apply]
      rfl
    · have hp' : p ∉ EndBundle.cyl (𝒰.surf i) (a.partFrame Φ hx hW hU).φ (a.partFrame Φ hx hW hU).U := fun h => hp (cyl_down (x := x) h).1
      rw [Φ.rd_notMem z1 hp, (a.partFrame Φ hx hW hU).rd_notMem (fun y hy => by rw [(a.partEndCut Φ hx hW hU C).chi_zero fun h => hy ((a.partEndCut Φ hx hW hU C).χ.supp h), zero_smul]) hp']

omit [Fintype I] [DecidableEq I] in
include a in
lemma antiForm_part {φ : OpenPartialHomeomorph X.S ℂ} {x : (𝒰.surf i).S} (hφ : X.IsHolChart φ (𝒰.val i x)) {y : (𝒰.surf i).S} (hs : 𝒰.val i y ∈ φ.source) : (B' i).antiForm (down (𝒰.closed i) φ x) y = B.antiForm φ (𝒰.val i y) := by
  have h2 : (𝒰.surf i).dφ (down (𝒰.closed i) φ x) y = X.dφ φ (𝒰.val i y) := d_part (hU := 𝒰.closed i) (h := φ) (hφ.2.2 _ hs).1
  have h1 : EndBundle.lam (down (𝒰.closed i) φ x) y = EndBundle.lam φ (𝒰.val i y) := by simp only [EndBundle.lam, h2]; rfl
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [antiForm_apply, antiForm_apply, h1, a.P, a.K]

omit [Fintype I] [DecidableEq I] in
lemma pushF_part {k : ℕ} (hk : 2 ≤ k) (u : Mdl.Sp V k ((𝒰.sys i).w_pos m (a.partFrame Φ hx hW hU).x).le) (y : (𝒰.surf i).S) :
    Φ.pushF C.χ.χ hk (mapE hk (.refl ℝ V) (a.wt_eq m) ((𝒰.sys i).w_pos m _).le (W.w_pos m Φ.x).le u) (𝒰.val i y) = (a.partFrame Φ hx hW hU).pushF (a.partEndCut Φ hx hW hU C).χ.χ hk u y := by
  by_cases hs : 𝒰.val i y ∈ Φ.U
  · have hy : y ∈ (𝒰.sys i).pts ↔ 𝒰.val i y ∈ W.pts := pts_restr (𝒰.sat i)
    rw [pushF, pushF, a.push_part hk]
    by_cases h : y ∈ (𝒰.sys i).pts
    · rw [if_pos h, if_pos (hy.1 h)]
    · rw [if_neg h, if_neg fun h' => h (hy.2 h')]
      exact congrArg (fun L => L ((a.partFrame Φ hx hW hU).push (a.partEndCut Φ hx hW hU C).χ.χ hk u y)) (a.antiForm_part (by have h := Φ.hφ; rw [← hx] at h; exact h) (Φ.sub hs)).symm
  · rw [Φ.pushF_off C.χ hk _ fun h => hs (C.χ.supp h), (a.partFrame Φ hx hW hU).pushF_off (a.partEndCut Φ hx hW hU C).χ hk _ fun h => hs (C.χ.supp (tsupport_partCut C.χ h))]

include hi in
/-- **The exchange at a puncture of the part**, on the forms. -/
theorem forms_part (v : ∀ i, ((B' i).sp ℓ hℓ) m) (u) :
    M.spliceF.equiv (a.formS hℓ m v, mapE (two_le hℓ m) (.refl ℝ V) (a.wt_eq m) ((𝒰.sys i).w_pos m _).le (W.w_pos m Φ.x).le u) =
      (a.formS hℓ m (update v i (M'.spliceF.equiv (v i, u)).1), mapE (two_le hℓ m) (.refl ℝ V) (a.wt_eq m) ((𝒰.sys i).w_pos m _).le (W.w_pos m Φ.x).le (M'.spliceF.equiv (v i, u)).2) := by
  have hk := two_le hℓ m
  refine Prod.ext (B.ev_inj fun y => ?_) (Mdl.val_injective hk fun p => ?_)
  · obtain ⟨j, y, rfl⟩ := 𝒰.exists_val y
    change B.ev hℓ m _ (M.cF (a.formS hℓ m v) - M.eF (mapE hk (.refl ℝ V) (a.wt_eq m) ((𝒰.sys i).w_pos m _).le (W.w_pos m Φ.x).le u)) = _
    rw [formS_apply, map_sub, M.cF_apply, M.eF_apply, formS_apply]
    by_cases hj : j = i
    · subst hj
      rw [update_self, a.pushF_part hk]
      change _ = (B' j).ev hℓ m y (M'.cF (v j) - M'.eF u)
      rw [map_sub, M'.cF_apply, M'.eF_apply]; rfl
    · have h1 : 𝒰.val j y ∉ tsupport C.χ.χ := fun h => off_part hj hi y (C.χ.supp h)
      rw [update_of_ne hj, Φ.pushF_off C.χ hk _ h1, C.off _ h1, one_smul, smul_zero, sub_zero]
  · change Mdl.val hk (M.rF (a.formS hℓ m v) + M.kF (mapE hk (.refl ℝ V) _ _ _ u)) p = Mdl.val hk (mapE hk (.refl ℝ V) _ _ _ (M'.rF (v i) + M'.kF u)) p
    have a1 : Mdl.val hk (M'.rF (v i) + M'.kF u) p = Mdl.val hk (M'.rF (v i)) p + Mdl.val hk (M'.kF u) p := map_add (Mdl.valL hk p) _ _
    have a2 : Mdl.val hk (M.rF (a.formS hℓ m v) + M.kF (mapE hk (.refl ℝ V) (a.wt_eq m) ((𝒰.sys i).w_pos m _).le (W.w_pos m Φ.x).le u)) p =
      Mdl.val hk (M.rF (a.formS hℓ m v)) p + Mdl.val hk (M.kF (mapE hk (.refl ℝ V) (a.wt_eq m) ((𝒰.sys i).w_pos m _).le (W.w_pos m Φ.x).le u)) p := map_add (Mdl.valL hk p) _ _
    rw [val_mapE, a1, a2, M.rF_apply, M.kF_apply, M'.rF_apply, M'.kF_apply, val_mapE, a.cc_part hi]
    congr 1
    by_cases hp : p ∈ EndBundle.cyl X Φ.φ Φ.U
    · have hp' : p ∈ EndBundle.cyl (𝒰.surf i) (a.partFrame Φ hx hW hU).φ (a.partFrame Φ hx hW hU).U := cyl_up (x := x) hi hp
      have h1 : (𝒰.surf i).ds (a.partFrame Φ hx hW hU).φ ((𝒰.surf i).polar (a.partFrame Φ hx hW hU).φ p) = X.ds Φ.φ (𝒰.val i ((𝒰.surf i).polar (a.partFrame Φ hx hW hU).φ p)) :=
        ds_down (by have h := Φ.hφ; rw [← hx] at h; exact h) (mem_down_source.2 (Φ.sub hp'.2))
      rw [Φ.rd_mem hp, (a.partFrame Φ hx hW hU).rd_mem hp', h1, ← (cyl_down (x := x) hp').2, formS_apply]
      rfl
    · have hp' : p ∉ EndBundle.cyl (𝒰.surf i) (a.partFrame Φ hx hW hU).φ (a.partFrame Φ hx hW hU).U := fun h => hp (cyl_down (x := x) h).1
      rw [Φ.rd_notMem (fun y hy => by rw [C.chi_zero fun h => hy (C.χ.supp h), mul_zero, zero_smul]) hp, (a.partFrame Φ hx hW hU).rd_notMem (fun y hy => by
        rw [(a.partEndCut Φ hx hW hU C).chi_zero fun h => hy ((a.partEndCut Φ hx hW hU C).χ.supp h), mul_zero, zero_smul]) hp']

end One

/-! ## 3. All punctures -/

section All

open EndSystem.EndBundle.PunctureFrames

variable (𝓕 : B.PunctureFrames A)

variable (𝒰) in
/-- The punctures of a part, as punctures of `X`. -/
def pt (i : I) (x : (𝒰.sys i).Γ) : W.Γ := ⟨𝒰.val i x.1, x.2⟩

lemma pt_injective (i : I) : Injective (pt 𝒰 i) := fun _ _ h => Subtype.ext (pval_injective (hU := 𝒰.closed i) (show 𝒰.val i _ = 𝒰.val i _ from congrArg (fun z : W.Γ => z.1) h))

lemma pt_ne {i j : I} (h : i ≠ j) (x : (𝒰.sys i).Γ) (y : (𝒰.sys j).Γ) : pt 𝒰 i x ≠ pt 𝒰 j y := fun e => by
  have e' : 𝒰.val i x.1 = 𝒰.val j y.1 := congrArg Subtype.val e
  exact h ((𝒰.cover (𝒰.val i x.1)).unique (pval_mem x.1) (e' ▸ pval_mem y.1))

lemma exists_pt (x : W.Γ) : ∃ i z, pt 𝒰 i z = x := by
  obtain ⟨i, y, h⟩ := 𝒰.exists_val x.1
  exact ⟨i, ⟨y, show 𝒰.val i y ∈ W.Γ from h ▸ x.2⟩, Subtype.ext h⟩

/-- **The frames on the parts.** -/
abbrev partFrames (i : I) : (B' i).PunctureFrames (A' i) where
  V x := 𝓕.V (pt 𝒰 i x)
  Φ x := a.partFrame (𝓕.Φ (pt 𝒰 i x)) (x := x.1) (𝓕.at_x (pt 𝒰 i x)).symm (Or.inl x.2) (𝓕.mem _)
  at_x _ := rfl
  mem x := by
    change 𝒰.val i x.1 ∈ (𝓕.Φ (pt 𝒰 i x)).U
    have h := 𝓕.mem (pt 𝒰 i x)
    rwa [𝓕.at_x] at h

variable {𝓕 hB hB' hℓ}

/-- **The cut-off functions on the parts.** -/
def partCuts (𝒞 : Cuts 𝓕 hB hℓ m) (i : I) : Cuts (a.partFrames 𝓕 i) (hB' i) hℓ m where
  χ x := partCut i (𝒞.χ (pt 𝒰 i x))
  one x := (congrArg (𝒞.χ (pt 𝒰 i x)).χ (𝓕.at_x (pt 𝒰 i x)).symm).trans (𝒞.one (pt 𝒰 i x))
  C x := a.partEndCut (𝓕.Φ (pt 𝒰 i x)) (𝓕.at_x (pt 𝒰 i x)).symm (Or.inl x.2) (𝓕.mem _) (𝒞.C (pt 𝒰 i x))
  M x := (((a.partFrames 𝓕 i).Φ x).nonempty_endMaps _ (hB' i) hℓ m ((a.partFrames 𝓕 i).mem_Γ x) ((a.partFrames 𝓕 i).mem x)).some
  pos x y := 𝒞.pos (pt 𝒰 i x) (𝒰.val i y)
  disj _ _ h := ((𝒞.disj _ _ fun h' => h (pt_injective i h')).preimage (𝒰.val i)).mono (tsupport_partCut _) (tsupport_partCut _)

variable [DecidableEq W.Γ] [Fintype W.Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] [∀ i, Fintype (𝒰.sys i).Γ]

/-- **The terms with the loops `S_x`, `x ∈ s`**, on the parts. -/
theorem term_split (hi : ∀ i x, (𝓕.Φ (pt 𝒰 i x)).U ⊆ 𝒰.U i) (𝒞 : Cuts 𝓕 hB hℓ m) (s : Finset W.Γ) (t : ∀ i, Finset (𝒰.sys i).Γ) (ht : ∀ i x, x ∈ t i ↔ pt 𝒰 i x ∈ s) :
    IsSplit 𝒰 B B' (𝒞.term s) fun i => (a.partCuts (hB' := hB') 𝒞 i).term (t i) := by
  refine ⟨a.P, a.K, fun i y hy => ?_⟩
  have h2 : ∀ x, ((a.partFrames 𝓕 i).Φ x).exTerm ((a.partCuts (hB' := hB') 𝒞 i).χ x).χ (Mdl.zeroLoop _) y = (𝓕.Φ (pt 𝒰 i x)).exTerm (𝒞.χ (pt 𝒰 i x)).χ (Mdl.zeroLoop _) (𝒰.val i y) := fun x => by
    change (𝒞.χ (pt 𝒰 i x)).χ (𝒰.val i y) • ((B' i).antiForm (down (𝒰.closed i) (𝓕.Φ (pt 𝒰 i x)).φ x.1) y ∘L ((a.partFrames 𝓕 i).Φ x).exCoef (Mdl.zeroLoop _) y) =
      (𝒞.χ (pt 𝒰 i x)).χ (𝒰.val i y) • (B.antiForm (𝓕.Φ (pt 𝒰 i x)).φ (𝒰.val i y) ∘L (𝓕.Φ (pt 𝒰 i x)).exCoef (Mdl.zeroLoop _) (𝒰.val i y))
    by_cases hs : 𝒰.val i y ∈ (𝓕.Φ (pt 𝒰 i x)).U
    · rw [a.antiForm_part (by have h := (𝓕.Φ (pt 𝒰 i x)).hφ; rw [𝓕.at_x] at h; exact h) ((𝓕.Φ (pt 𝒰 i x)).sub hs)]
      rfl
    · have h3 : (𝒞.χ (pt 𝒰 i x)).χ (𝒰.val i y) = 0 := image_eq_zero_of_notMem_tsupport fun h => hs ((𝒞.χ (pt 𝒰 i x)).supp h)
      rw [h3, zero_smul, zero_smul]
  simp only [Cuts.term, PunctureFrames.term, Pi.add_apply, Finset.sum_apply]
  rw [a.A i y hy]
  congr 1
  rw [Finset.sum_congr rfl fun x _ => h2 x, ← Finset.sum_image (f := fun x => (𝓕.Φ x).exTerm (𝒞.χ x).χ (Mdl.zeroLoop _) (𝒰.val i y)) (g := pt 𝒰 i) fun x _ x' _ h => pt_injective i h]
  refine Finset.sum_subset (fun x hx => ?_) fun x hx hx' => ?_
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_compl.2 fun h => Finset.mem_compl.1 hz ((ht i z).2 h)
  · obtain ⟨j, z, rfl⟩ := exists_pt (𝒰 := 𝒰) x
    refine (𝓕.Φ (pt 𝒰 j z)).exTerm_off _ fun h => ?_
    obtain rfl : i = j := (𝒰.cover (𝒰.val i y)).unique (pval_mem y) (hi j z ((𝒞.χ _).supp h))
    exact hx' (Finset.mem_image_of_mem _ (Finset.mem_compl.2 fun h' => Finset.mem_compl.1 hx ((ht i z).1 h')))

omit [DecidableEq W.Γ] [Fintype W.Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] [∀ i, Fintype (𝒰.sys i).Γ] in
/-- The operators of an end, on the part and on `X`. -/
theorem near_end (m ℓ : ℕ) (hℓ : 2 ≤ ℓ) (i : I) (x : (𝒰.sys i).Γ) :
    Near (mapE (two_le' hℓ m) (.refl ℝ (𝓕.V (pt 𝒰 i x))) (congrArg (W.w m) (𝓕.at_x (pt 𝒰 i x)).symm) ((𝒰.sys i).w_pos m x.1).le (W.w_pos m (𝓕.Φ (pt 𝒰 i x)).x).le) (mapE (two_le hℓ m) (.refl ℝ (𝓕.V (pt 𝒰 i x))) (congrArg (W.w m) (𝓕.at_x (pt 𝒰 i x)).symm) ((𝒰.sys i).w_pos m x.1).le (W.w_pos m (𝓕.Φ (pt 𝒰 i x)).x).le)
      (capF (capGap_frame (S := ((a.partFrames 𝓕 i).Φ x).loop) m ((a.partFrames 𝓕 i).Φ x).gap) (ℓ + m)) (capF (capGap_frame (S := (𝓕.Φ (pt 𝒰 i x)).loop) m (𝓕.Φ (pt 𝒰 i x)).gap) (ℓ + m)) :=
  near_mapE (two_le hℓ m) (congrArg (W.w m) (𝓕.at_x (pt 𝒰 i x)).symm) (fun _ => rfl) (fun _ _ => rfl) _ _

omit [DecidableEq W.Γ] [Fintype W.Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] [∀ i, Fintype (𝒰.sys i).Γ] in
/-- The same for the loops `0`. -/
theorem near_zero (m ℓ : ℕ) (hℓ : 2 ≤ ℓ) (i : I) (x : (𝒰.sys i).Γ) :
    Near (mapE (two_le' hℓ m) (.refl ℝ (𝓕.V (pt 𝒰 i x))) (congrArg (W.w m) (𝓕.at_x (pt 𝒰 i x)).symm) ((𝒰.sys i).w_pos m x.1).le (W.w_pos m (𝓕.Φ (pt 𝒰 i x)).x).le) (mapE (two_le hℓ m) (.refl ℝ (𝓕.V (pt 𝒰 i x))) (congrArg (W.w m) (𝓕.at_x (pt 𝒰 i x)).symm) ((𝒰.sys i).w_pos m x.1).le (W.w_pos m (𝓕.Φ (pt 𝒰 i x)).x).le)
      (capF (capGap_frame (S := Mdl.zeroLoop ((a.partFrames 𝓕 i).V x)) m ((a.partFrames 𝓕 i).adm_zero x)) (ℓ + m)) (capF (capGap_frame (S := Mdl.zeroLoop (𝓕.V (pt 𝒰 i x))) m (𝓕.adm_zero (pt 𝒰 i x))) (ℓ + m)) :=
  near_mapE (two_le hℓ m) (congrArg (W.w m) (𝓕.at_x (pt 𝒰 i x)).symm) (fun _ => rfl) (fun _ _ => rfl) _ _

end All

/-! ## 4. Two parts -/

section Two

variable {𝒰 : W.Partition Bool} {B' : ∀ i, (𝒰.sys i).EndBundle F} {A' : ∀ i, (𝒰.surf i).S → F →L[ℝ] E2 →L[ℝ] F} {hB : B.IsMatched} {hB' : ∀ i, (B' i).IsMatched} {hℓ : 2 ≤ ℓ}

/-- The sections on two parts. -/
def secU (a : IsSplit 𝒰 B B' A A') (hB : B.IsMatched) (hB' : ∀ i, (B' i).IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ) : ((sec (hB' true) ℓ hℓ) m × (sec (hB' false) ℓ hℓ) m) ≃L[ℝ] (sec hB ℓ hℓ) m := (boolE fun i => (sec (hB' i) ℓ hℓ) m).trans (a.secS hB hB' hℓ m)

/-- The forms on two parts. -/
def formU (a : IsSplit 𝒰 B B' A A') (hℓ : 2 ≤ ℓ) (m : ℕ) : (((B' true).sp ℓ hℓ) m × ((B' false).sp ℓ hℓ) m) ≃L[ℝ] (B.sp ℓ hℓ) m := (boolE fun i => ((B' i).sp ℓ hℓ) m).trans (a.formS hℓ m)

/-- **The operator on `X` is the direct sum.** -/
theorem near_split (a : IsSplit 𝒰 B B' A A') (hA : B.IsZeroOrder A) (hA' : ∀ i, (B' i).IsZeroOrder (A' i)) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (hE' : ∀ i, ∀ x ∈ (𝒰.sys i).pts, ∃ U, x ∈ U ∧ HasFrame (B' i) (A' i) U) :
    Near (a.secU hB hB' (hℓ.trans (Nat.le_succ ℓ)) m) (a.formU hℓ m) (SFT.Orientation.prodOp (crF m (hB' true) hℓ (hA' true) (hE' true)) (crF m (hB' false) hℓ (hA' false) (hE' false))) (crF m hB hℓ hA hE) :=
  near_of_eq fun v => (a.crF_split hB hB' hℓ hA hA' hE hE' (boolE (fun i => (sec (hB' i) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) v)).trans (congrArg (a.formS hℓ m) (funext fun i => by cases i <;> rfl))

/-- **The complex orientation of a disjoint union** is the sum of the complex orientations. -/
theorem glue_surfCx_split (a : IsSplit 𝒰 B B' A A') (h : IsCxMatched B) (h' : ∀ i, IsCxMatched (B' i)) (hA : B.IsZeroOrder A) (hA' : ∀ i, (B' i).IsZeroOrder (A' i)) (hE) (hE') (hZ : ZeroEnds B A) (hZ' : ∀ i, ZeroEnds (B' i) (A' i)) :
    glue (a.near_split (hB := hB) (hB' := hB') (hℓ := hℓ) (m := m) hA hA' hE hE') (sumRay (surfCx m (hB' true) hℓ (h' true) (hA' true) (hE' true) (hZ' true)) (surfCx m (hB' false) hℓ (h' false) (hA' false) (hE' false) (hZ' false))) = surfCx m hB hℓ h hA hE hZ := by
  rw [surfCx, surfCx, sumRay_cplxOr]
  refine glue_cplxOr _ _ _ _ _ _ _ (fun v => sev_inj hB fun y => ?_) fun v => B.ev_inj fun y => ?_
  · obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y
    change sev hB _ m _ (a.secS hB hB' _ m _) = sev hB _ m _ ((BunMap.J h).secMap m hB hB _ (a.secS hB hB' _ m _))
    rw [secS_apply, BunMap.secMap_apply, secS_apply]
    cases i
    · exact (BunMap.secMap_apply (BunMap.J (h' false)) v.2 y).trans (congrArg (fun L : F →L[ℝ] F => L _) (a.K false y))
    · exact (BunMap.secMap_apply (BunMap.J (h' true)) v.1 y).trans (congrArg (fun L : F →L[ℝ] F => L _) (a.K true y))
  · obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y
    change B.ev hℓ m _ (a.formS hℓ m _) = B.ev hℓ m _ ((BunMap.J h).formMap m hℓ (a.formS hℓ m _))
    rw [formS_apply, BunMap.formMap_apply, formS_apply]
    cases i
    · exact (BunMap.formMap_apply (BunMap.J (h' false)) v.2 y).trans (congrArg (fun L : F →L[ℝ] F => L ∘L _) (a.K false y))
    · exact (BunMap.formMap_apply (BunMap.J (h' true)) v.1 y).trans (congrArg (fun L : F →L[ℝ] F => L ∘L _) (a.K true y))

variable {𝓕 : B.PunctureFrames A} [DecidableEq W.Γ] [Fintype W.Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] [∀ i, Fintype (𝒰.sys i).Γ] {hA : B.IsZeroOrder A} {hA' : ∀ i, (B' i).IsZeroOrder (A' i)} {hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U}
  {hE' : ∀ i, ∀ x ∈ (𝒰.sys i).pts, ∃ U, x ∈ U ∧ HasFrame (B' i) (A' i) U} {h : IsCxMatched B} {h' : ∀ i, IsCxMatched (B' i)}

omit [Fintype W.Γ] in
lemma mem_union {s : ∀ i, Finset (𝒰.sys i).Γ} {t : Finset W.Γ} (ht : (s true).image (pt 𝒰 true) ∪ (s false).image (pt 𝒰 false) = t) (i : Bool) (x : (𝒰.sys i).Γ) : x ∈ s i ↔ pt 𝒰 i x ∈ t := by
  subst ht
  simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · cases i
    · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
  · obtain ⟨z, hz, e⟩ | ⟨z, hz, e⟩ := hx <;> cases i
    · exact absurd e (pt_ne (by decide) _ _)
    · exact pt_injective _ e ▸ hz
    · exact pt_injective _ e ▸ hz
    · exact absurd e (pt_ne (by decide) _ _)

set_option maxHeartbeats 1600000 in
/-- **The exchange systems of the parts give the one of `X`.** -/
theorem unionData (a : IsSplit 𝒰 B B' A A') (hi : ∀ i x, (𝓕.Φ (pt 𝒰 i x)).U ⊆ 𝒰.U i) (𝒞 : Cuts 𝓕 hB hℓ m) {u : EndOrs 𝓕 m ℓ} {u' : ∀ i, EndOrs (a.partFrames 𝓕 i) m ℓ} (hu : ∀ i x, glue (a.near_end m ℓ hℓ i x) (u' i x) = u (pt 𝒰 i x)) :
    EndExchange.UnionData (surfStart (a.partCuts (hB' := hB') 𝒞 true) (h' true) (hA' true) (hE' true) (u' true)) (surfStart (a.partCuts (hB' := hB') 𝒞 false) (h' false) (hA' false) (hE' false) (u' false)) (surfStart 𝒞 h hA hE u)
      (pt 𝒰 true) (pt 𝒰 false) (a.secU hB hB' (hℓ.trans (Nat.le_succ ℓ)) m) (a.formU hℓ m)
      (fun x => mapE (two_le' hℓ m) (.refl ℝ (𝓕.V (pt 𝒰 true x))) (congrArg (W.w m) (𝓕.at_x (pt 𝒰 true x)).symm) ((𝒰.sys true).w_pos m x.1).le (W.w_pos m (𝓕.Φ (pt 𝒰 true x)).x).le)
      (fun x => mapE (two_le hℓ m) (.refl ℝ (𝓕.V (pt 𝒰 true x))) (congrArg (W.w m) (𝓕.at_x (pt 𝒰 true x)).symm) ((𝒰.sys true).w_pos m x.1).le (W.w_pos m (𝓕.Φ (pt 𝒰 true x)).x).le)
      (fun x => mapE (two_le' hℓ m) (.refl ℝ (𝓕.V (pt 𝒰 false x))) (congrArg (W.w m) (𝓕.at_x (pt 𝒰 false x)).symm) ((𝒰.sys false).w_pos m x.1).le (W.w_pos m (𝓕.Φ (pt 𝒰 false x)).x).le)
      (fun x => mapE (two_le hℓ m) (.refl ℝ (𝓕.V (pt 𝒰 false x))) (congrArg (W.w m) (𝓕.at_x (pt 𝒰 false x)).symm) ((𝒰.sys false).w_pos m x.1).le (W.w_pos m (𝓕.Φ (pt 𝒰 false x)).x).le) := by
  have hT : ∀ (s : ∀ i, Finset (𝒰.sys i).Γ) (t : Finset W.Γ), (s true).image (pt 𝒰 true) ∪ (s false).image (pt 𝒰 false) = t → IsSplit 𝒰 B B' (𝒞.term t) fun i => (a.partCuts (hB' := hB') 𝒞 i).term (s i) := fun s t ht => a.term_split hi 𝒞 t s (mem_union ht)
  have hTn : ∀ s₁ s₂ t, s₁.image (pt 𝒰 true) ∪ s₂.image (pt 𝒰 false) = t → Near (a.secU hB hB' (hℓ.trans (Nat.le_succ ℓ)) m) (a.formU hℓ m)
      (SFT.Orientation.prodOp ((surfEx (a.partCuts (hB' := hB') 𝒞 true) (hA' true) (hE' true)).T s₁) ((surfEx (a.partCuts (hB' := hB') 𝒞 false) (hA' false) (hE' false)).T s₂)) ((surfEx 𝒞 hA hE).T t) := fun s₁ s₂ t ht =>
    (hT (fun i => match i with | true => s₁ | false => s₂) t ht).near_split (𝒞.isZeroOrder hA t) (fun i => (a.partCuts (hB' := hB') 𝒞 i).isZeroOrder (hA' i) _) (𝒞.hasFrame hE t) fun i => (a.partCuts (hB' := hB') 𝒞 i).hasFrame (hE' i) _
  exact
  { inj₁ := pt_injective _
    inj₂ := pt_injective _
    ne := pt_ne (by decide)
    T := hTn
    U₁ := a.near_end m ℓ hℓ true
    Z₁ := a.near_zero m ℓ hℓ true
    U₂ := a.near_end m ℓ hℓ false
    Z₂ := a.near_zero m ℓ hℓ false
    A₁ := fun x v w p => (a.secs_part hB hB' hℓ (hi true x) (𝒞.M (pt 𝒰 true x)) ((a.partCuts (hB' := hB') 𝒞 true).M x) (boolE (fun i => (sec (hB' i) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (v, w)) p).trans
      (Prod.ext (congrArg (a.secS hB hB' (hℓ.trans (Nat.le_succ ℓ)) m) (funext fun i => by cases i <;> rfl)) rfl)
    A₁' := fun x v w p => (a.forms_part hB hB' hℓ (hi true x) (𝒞.M (pt 𝒰 true x)) ((a.partCuts (hB' := hB') 𝒞 true).M x) (boolE (fun i => ((B' i).sp ℓ hℓ) m) (v, w)) p).trans
      (Prod.ext (congrArg (a.formS hℓ m) (funext fun i => by cases i <;> rfl)) rfl)
    A₂ := fun x v w p => (a.secs_part hB hB' hℓ (hi false x) (𝒞.M (pt 𝒰 false x)) ((a.partCuts (hB' := hB') 𝒞 false).M x) (boolE (fun i => (sec (hB' i) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (v, w)) p).trans
      (Prod.ext (congrArg (a.secS hB hB' (hℓ.trans (Nat.le_succ ℓ)) m) (funext fun i => by cases i <;> rfl)) rfl)
    A₂' := fun x v w p => (a.forms_part hB hB' hℓ (hi false x) (𝒞.M (pt 𝒰 false x)) ((a.partCuts (hB' := hB') 𝒞 false).M x) (boolE (fun i => ((B' i).sp ℓ hℓ) m) (v, w)) p).trans
      (Prod.ext (congrArg (a.formS hℓ m) (funext fun i => by cases i <;> rfl)) rfl)
    c := (hT (fun _ => ∅) ∅ (by simp)).glue_surfCx_split h h' (𝒞.isZeroOrder hA ∅) (fun i => (a.partCuts (hB' := hB') 𝒞 i).isZeroOrder (hA' i) ∅) (𝒞.hasFrame hE ∅) (fun i => (a.partCuts (hB' := hB') 𝒞 i).hasFrame (hE' i) ∅) 𝒞.zeroEnds fun i => (a.partCuts (hB' := hB') 𝒞 i).zeroEnds
    u₁ := hu true
    z₁ := fun x => glue_mapE_zeroOr (two_le hℓ m) _ (fun _ => rfl) _ _ _
    u₂ := hu false
    z₂ := fun x => glue_mapE_zeroOr (two_le hℓ m) _ (fun _ => rfl) _ _ _ }

set_option maxHeartbeats 1600000 in
/-- **The orientation of a disjoint union** is the sum of the orientations: the ends of the first part come first, then those of the second part (the last end stands first in the list). -/
theorem _root_.SFT.Orientation.IsSurfOr.union (a : IsSplit 𝒰 B B' A A') (hi : ∀ i x, (𝓕.Φ (pt 𝒰 i x)).U ⊆ 𝒰.U i) (𝒞 : Cuts 𝓕 hB hℓ m) {𝒞' : ∀ i, Cuts (a.partFrames 𝓕 i) (hB' i) hℓ m} {u : EndOrs 𝓕 m ℓ} {u' : ∀ i, EndOrs (a.partFrames 𝓕 i) m ℓ}
    (hu : ∀ i x, glue (a.near_end m ℓ hℓ i x) (u' i x) = u (pt 𝒰 i x)) {l : ∀ i, List (𝒰.sys i).Γ} {r : ∀ i, Or (crF m (hB' i) hℓ (hA' i) (hE' i))} (hr : ∀ i, IsSurfOr (𝒞' i) (h' i) (hA' i) (hE' i) (u' i) (l i) (r i)) :
    IsSurfOr 𝒞 h hA hE u ((l false).map (pt 𝒰 false) ++ (l true).map (pt 𝒰 true)) (glue (a.near_split hA hA' hE hE') (sumRay (r true) (r false))) := by
  have hs : (Finset.univ : Finset (𝒰.sys true).Γ).image (pt 𝒰 true) ∪ (Finset.univ : Finset (𝒰.sys false).Γ).image (pt 𝒰 false) = Finset.univ := Finset.eq_univ_iff_forall.2 fun x => by
    obtain ⟨i, z, rfl⟩ := exists_pt (𝒰 := 𝒰) x
    cases i
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))
  have D := a.unionData (hB' := hB') (h := h) (h' := h') (hA := hA) (hA' := hA') (hE := hE) (hE' := hE') hi 𝒞 hu
  have key := EndExchange.Glued.unionσ D (even_par_surf (h' false) ((a.partCuts (hB' := hB') 𝒞 false).isZeroOrder (hA' false) ∅) ((a.partCuts (hB' := hB') 𝒞 false).hasFrame (hE' false) ∅) (a.partCuts (hB' := hB') 𝒞 false).zeroEnds) hs ((hr true).cuts (a.partCuts 𝒞 true)) ((hr false).cuts (a.partCuts 𝒞 false))
  have c1 := cpt_univ (a.partCuts (hB' := hB') 𝒞 true) (hA' true) (hE' true)
  have c2 := cpt_univ (a.partCuts (hB' := hB') 𝒞 false) (hA' false) (hE' false)
  have k1 := (near_refl (Cpt.sum c1 c2)).trans (D.T _ _ _ hs)
  have N := a.near_split (hB := hB) (hB' := hB') (hℓ := hℓ) (m := m) hA hA' hE hE'
  have k2 := N.trans (near_refl (cpt_univ 𝒞 hA hE))
  have e : SFT.Orientation.tr (cpt_univ 𝒞 hA hE) (glue N (sumRay (r true) (r false))) = glue (D.T _ _ _ hs) (sumRay (SFT.Orientation.tr c1 (r true)) (SFT.Orientation.tr c2 (r false))) := by
    rw [← tr_sum c1 c2 (Cpt.sum c1 c2), ← glue_refl_eq_tr, ← glue_refl_eq_tr, glue_glue _ _ k1, glue_glue _ _ k2]
    exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _
  exact Eq.mpr (congrArg (EndExchange.Glued _ _ _) e) key

set_option maxHeartbeats 1600000 in
/-- **The orientation of a disjoint union for any order of the ends**, with the sign of the permutation of the odd ends. -/
theorem _root_.SFT.Orientation.IsSurfOr.union_perm (a : IsSplit 𝒰 B B' A A') (hi : ∀ i x, (𝓕.Φ (pt 𝒰 i x)).U ⊆ 𝒰.U i) (𝒞 : Cuts 𝓕 hB hℓ m) {𝒞' : ∀ i, Cuts (a.partFrames 𝓕 i) (hB' i) hℓ m} {u : EndOrs 𝓕 m ℓ} {u' : ∀ i, EndOrs (a.partFrames 𝓕 i) m ℓ}
    (hu : ∀ i x, glue (a.near_end m ℓ hℓ i x) (u' i x) = u (pt 𝒰 i x)) {l : ∀ i, List (𝒰.sys i).Γ} {r : ∀ i, Or (crF m (hB' i) hℓ (hA' i) (hE' i))} (hr : ∀ i, IsSurfOr (𝒞' i) (h' i) (hA' i) (hE' i) (u' i) (l i) (r i)) {l' : List W.Γ}
    (hl : ((l false).map (pt 𝒰 false) ++ (l true).map (pt 𝒰 true)).Perm l') :
    IsSurfOr 𝒞 h hA hE u l' (sgZ (Weyl.koszulExp (endPr 𝓕 m ℓ) ((l false).map (pt 𝒰 false) ++ (l true).map (pt 𝒰 true)) l') (glue (a.near_split hA hA' hE hE') (sumRay (r true) (r false)))) :=
  (IsSurfOr.union a hi 𝒞 hu hr).perm hl

end Two

end IsSplit

end EndSystem.Partition

end SFT
