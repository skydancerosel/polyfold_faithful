import SFT.Building.IndexCloseDense

/-!
# The index of the trivial bundle over a punctured surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`F` is a complex vector space of finite dimension, `Γ` the set of the punctures, `D` the set of the nodal pairs with weights. The operator `∂̄` on the sections of the trivial bundle, which decay at
the punctures with weights in `(0, 2π)` and have the same asymptotic constant at the two points of a nodal pair, is compared with `∂̄` on the smooth functions `s` on the closed surface with `s = 0`
on `Γ` and `s(x) = s(y)` for the pairs `{x, y}` in `D`.

* `jump`: the values at the punctures and the differences at the nodal pairs; `jump_surjective`.
* `closedOp`: `∂̄` on the closed surface, on the functions with these conditions.
* **`exists_kernel_equiv`**: the two kernels agree; `exists_split`: each form is `∂̄h` plus a smooth form.
* **`index_eq_closedOp`**: the two operators have the same index.
* **`index_closed`**: `ind ∂̄ = 2 ind_ℂ - (#Γ + #D) dim_ℝ F`, `ind_ℂ` the index of `∂̄` on all smooth functions with values in `F`.
* **`index_triv`**: `ind ∂̄ = dim_ℝ F · (1 + #N - g_a - #Γ - #D)`; `N`, `g_a` are the nodal pairs and the arithmetic genus of `X.conn`, the closed surface with nodal pairs for which it is connected.
* **`index_triv_of_decays`**: the same for `∂̄ + A`, if `A` decays at the points with weights.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-! ## 1. The conditions at the punctures and at the nodal pairs -/

/-- The two points of a nodal pair, in some order. -/
def pFst (p : W.D) : X.S := (Quot.out p.1).1

/-- The two points of a nodal pair, in some order. -/
def pSnd (p : W.D) : X.S := (Quot.out p.1).2

lemma pair_eq (p : W.D) : s(pFst p, pSnd p) = p.1 := Quot.out_eq p.1
lemma pFst_mem (p : W.D) : pFst p ∈ p.1 := by rw [← pair_eq p]; exact Sym2.mem_mk_left _ _
lemma pSnd_mem (p : W.D) : pSnd p ∈ p.1 := by rw [← pair_eq p]; exact Sym2.mem_mk_right _ _

lemma pFst_ne_pSnd (p q : W.D) : pFst p ≠ pSnd q := fun h => by
  have h1 : p = q := Subtype.ext (X.disjoint _ (W.sub p.2) _ (W.sub q.2) _ (pFst_mem p) (h ▸ pSnd_mem q))
  subst h1
  exact X.not_diag _ (W.sub p.2) (by rw [← pair_eq p]; exact h)

lemma pFst_injective : Injective (pFst (W := W)) := fun p q h =>
  Subtype.ext (X.disjoint _ (W.sub p.2) _ (W.sub q.2) _ (pFst_mem p) (h ▸ pFst_mem q))

/-- **Smooth functions with given values at the points with weights.** -/
theorem exists_smooth_values (c : X.S → F) : ∃ s : X.S → F, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ s ∧ ∀ x ∈ W.pts, s x = c x := by
  classical
  let _ : Fintype W.pts := W.finite_pts.fintype
  have key : ∀ x : W.pts, ∃ χ : X.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧ χ x = 1 ∧ ∀ y ∈ W.pts, y ≠ x.1 → χ y = 0 := fun x => by
    obtain ⟨χ, h1⟩ := W.exists_cut (C := {x.1}) (U := (W.pts \ {x.1})ᶜ) isClosed_singleton (W.finite_pts.subset sdiff_subset).isClosed.isOpen_compl
      (singleton_subset_iff.2 fun h => h.2 rfl)
    exact ⟨χ.χ, χ.smooth, h1 _ rfl, fun y hy hne => image_eq_zero_of_notMem_tsupport fun h => χ.supp h ⟨hy, hne⟩⟩
  choose χ h1 h2 h3 using key
  refine ⟨fun y => ∑ x, χ x y • c x, contMDiff_finsetSum fun x _ => (h1 x).smul contMDiff_const, fun x hx => ?_⟩
  beta_reduce
  rw [Finset.sum_eq_single ⟨x, hx⟩ (fun x' _ hne => by rw [h3 x' x hx fun h => hne (Subtype.ext h.symm), zero_smul]) fun h => absurd (Finset.mem_univ _) h, h2, one_smul]

variable [Nonempty X.S]

variable (W F) in
/-- **The values at the punctures and the differences at the nodal pairs.** -/
def jump : (gS X F).sec →ₗ[ℝ] (W.Γ → F) × (W.D → F) where
  toFun s := (fun x => s.1 x.1, fun p => s.1 (pFst p) - s.1 (pSnd p))
  map_add' s s' := Prod.ext rfl (funext fun p => add_sub_add_comm _ _ _ _)
  map_smul' c s := Prod.ext (funext fun x => Complex.coe_smul c _) (funext fun p => by
    change (c : ℂ) • s.1 (pFst p) - (c : ℂ) • s.1 (pSnd p) = c • (s.1 (pFst p) - s.1 (pSnd p))
    rw [← smul_sub, Complex.coe_smul])

/-- **The conditions are independent.** -/
theorem jump_surjective : Surjective (jump W F) := fun ⟨a, b⟩ => by
  classical
  let c : X.S → F := fun z => if h : z ∈ W.Γ then a ⟨z, h⟩ else if h : ∃ p : W.D, pFst p = z then b h.choose else 0
  obtain ⟨s, h1, h2⟩ := exists_smooth_values (W := W) c
  refine ⟨⟨s, mem_gS_sec.2 h1⟩, Prod.ext (funext fun x => ?_) (funext fun p => ?_)⟩
  · change s x.1 = a x
    rw [h2 _ (Or.inl x.2)]; exact dif_pos x.2
  · change s (pFst p) - s (pSnd p) = b p
    have e1 : c (pFst p) = b p := by
      have h : ∃ q : W.D, pFst q = pFst p := ⟨p, rfl⟩
      simp only [c]
      rw [dif_neg (W.disj p.1 p.2 _ (pFst_mem p)), dif_pos h, pFst_injective h.choose_spec]
    have e2 : c (pSnd p) = 0 := by
      simp only [c]
      rw [dif_neg (W.disj p.1 p.2 _ (pSnd_mem p)), dif_neg fun ⟨q, hq⟩ => pFst_ne_pSnd q p hq]
    rw [h2 _ (Or.inr ⟨p.1, p.2, pFst_mem p⟩), h2 _ (Or.inr ⟨p.1, p.2, pSnd_mem p⟩), e1, e2, sub_zero]

lemma jump_eq_zero_iff {s : (gS X F).sec} : jump W F s = 0 ↔ (∀ x ∈ W.Γ, s.1 x = 0) ∧ ∀ x y, s(x, y) ∈ W.D → s.1 x = s.1 y := by
  constructor
  · intro h
    refine ⟨fun x hx => congrFun (congrArg Prod.fst h) ⟨x, hx⟩, fun x y hxy => ?_⟩
    have h1 : s.1 (pFst ⟨_, hxy⟩) = s.1 (pSnd ⟨_, hxy⟩) := sub_eq_zero.1 (congrFun (congrArg Prod.snd h) ⟨_, hxy⟩)
    rcases Sym2.eq_iff.1 (pair_eq (W := W) ⟨_, hxy⟩) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rwa [h3, h4] at h1
    · rw [h3, h4] at h1; exact h1.symm
  · rintro ⟨h1, h2⟩
    exact Prod.ext (funext fun x => h1 x.1 x.2) (funext fun p => sub_eq_zero.2 (h2 _ _ (by rw [pair_eq p]; exact p.2)))

variable (W F) in
/-- `∂̄` on all smooth functions, over `ℝ`, with values in the forms off the points with weights. -/
def fullOp : (gS X F).sec →ₗ[ℝ] (gF W F).frm :=
  (((gS X F).enlargeFrm (T' := ptsF W) (Finset.empty_subset _)).toLinearMap ∘ₗ (gS X F).D).restrictScalars ℝ

variable (W F) in
/-- **`∂̄` on the closed surface**, on the smooth functions which vanish at the punctures and have equal values at the nodal pairs. -/
def closedOp : LinearMap.ker (jump W F) →ₗ[ℝ] (gF W F).frm := fullOp W F ∘ₗ (LinearMap.ker (jump W F)).subtype

/-! ## 2. The comparison -/

section Compare

variable {ℓ : ℕ} {hℓ : 2 ≤ ℓ}

lemma toForm_add (θ θ' : X.S → F) : toForm W (θ + θ') = toForm W θ + toForm W θ' :=
  toForm_eq ((isForm_toForm θ).add (isForm_toForm θ')) fun z hz => by
    rw [Pi.add_apply, Pi.add_apply, _root_.add_apply, toForm_ctr θ hz, toForm_ctr θ' hz]

lemma toForm_smul (c : ℝ) (θ : X.S → F) : toForm W ((c : ℂ) • θ) = c • toForm W θ :=
  toForm_eq ((isForm_toForm θ).smul c) fun z hz => by
    rw [Pi.smul_apply, Pi.smul_apply, _root_.smul_apply, toForm_ctr θ hz, Complex.coe_smul]

/-- `toForm` as a linear map. -/
def toFormL : (gF W F).frm →ₗ[ℝ] X.S → E2 →L[ℝ] F where
  toFun θ := toForm W θ.1
  map_add' _ _ := toForm_add _ _
  map_smul' c _ := toForm_smul c _

/-- **The smooth forms in the space of the forms of level `0`.** -/
theorem exists_formMap (hℓ : 2 ≤ ℓ) : ∃ j : (gF W F).frm →ₗ[ℝ] ((triv W F).sp ℓ hℓ) 0, Injective j ∧ (∀ θ y, (triv W F).ev hℓ 0 y (j θ) = toForm W θ.1 y) ∧
    LinearMap.range j = smoothForms W F hℓ := by
  let g : ((triv W F).sp ℓ hℓ) 0 →ₗ[ℝ] X.S → E2 →L[ℝ] F :=
    { toFun := fun v y => (triv W F).ev hℓ 0 y v, map_add' := fun v w => funext fun y => map_add _ v w, map_smul' := fun c v => funext fun y => map_smul _ c v }
  have hg : Injective g := fun v w h => (triv W F).ev_inj fun y => congrFun h y
  obtain ⟨j, hj⟩ := exists_linear_lift (toFormL (W := W) (F := F)) g hg fun θ => by
    obtain ⟨v, hv⟩ := (triv W F).exists_form (hℓ := hℓ) ((isSmoothF_toForm θ.2).mem_forms (ℓ := ℓ) (m := 0) (by omega))
    exact ⟨v, funext hv⟩
  have hj' : ∀ θ y, (triv W F).ev hℓ 0 y (j θ) = toForm W θ.1 y := fun θ y => congrFun (hj θ) y
  refine ⟨j, fun θ θ' h => Subtype.ext (toForm_injOn θ.2 θ'.2 (funext fun y => by rw [← hj', ← hj', h])), hj', le_antisymm ?_ fun v hv => ?_⟩
  · rintro _ ⟨θ, rfl⟩
    change IsSmoothF W fun y => (triv W F).ev hℓ 0 y (j θ)
    simp only [hj']; exact isSmoothF_toForm θ.2
  · obtain ⟨θ, h1, h2⟩ := exists_toForm (show IsSmoothF W fun y => (triv W F).ev hℓ 0 y v from hv)
    exact ⟨⟨θ, h1⟩, (triv W F).ev_inj fun y => by rw [hj']; exact congrFun h2 y⟩

/-- **The smooth functions with the conditions at the points with weights in the space of the sections of level `0`.** -/
theorem exists_secMap (hℓ : 2 ≤ ℓ) : ∃ i : LinearMap.ker (jump W F) →ₗ[ℝ] (sec (isMatched_triv W F) ℓ hℓ) 0, Injective i ∧
    ∀ s y, sev (isMatched_triv W F) hℓ 0 y (i s) = s.1.1 y := by
  let g : (sec (isMatched_triv W F) ℓ hℓ) 0 →ₗ[ℝ] X.S → F :=
    { toFun := fun v y => sev (isMatched_triv W F) hℓ 0 y v, map_add' := fun v w => funext fun y => map_add _ v w, map_smul' := fun c v => funext fun y => map_smul _ c v }
  have hg : Injective g := fun v w h => sev_inj _ fun y => congrFun h y
  let L : LinearMap.ker (jump W F) →ₗ[ℝ] X.S → F :=
    { toFun := fun s => s.1.1, map_add' := fun _ _ => rfl, map_smul' := fun c s => funext fun y => Complex.coe_smul c _ }
  obtain ⟨i, hi⟩ := exists_linear_lift L g hg fun s => by
    obtain ⟨h1, h2⟩ := jump_eq_zero_iff.1 s.2
    obtain ⟨v, hv⟩ := exists_sec (isMatched_triv W F) (secs_of_smooth (ℓ := ℓ) (hℓ := hℓ) (m := 0) (mem_gS_sec.1 s.1.2) h1 h2)
    exact ⟨v, funext hv⟩
  have hi' : ∀ s y, sev (isMatched_triv W F) hℓ 0 y (i s) = s.1.1 y := fun s y => congrFun (hi s) y
  exact ⟨i, fun s s' h => Subtype.ext (Subtype.ext (funext fun y => (hi' s y).symm.trans ((congrArg (fun v => sev (isMatched_triv W F) hℓ 0 y v) h).trans (hi' s' y)))), hi'⟩

variable {D : ScOperator (sec (isMatched_triv W F) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((triv W F).sp ℓ hℓ)}
  (hD : ∀ m v y, (triv W F).ev hℓ m y (D m v) = (triv W F).cr 0 (fun z => sev (isMatched_triv W F) (hℓ.trans (Nat.le_succ ℓ)) m z v) y)

lemma cr_zero (h : X.S → F) : (triv W F).cr 0 h = (triv W F).dbar h := funext fun y => by
  by_cases hy : y ∈ W.pts
  · rw [cr_pt _ _ hy, ((triv W F).isForm_dbar h).zero y hy]
  · rw [cr_off _ _ hy]; exact add_zero _

include hD in
/-- **Regularity**: a section `h` for which `∂̄h` is smooth on the closed surface is a smooth function on the closed surface. -/
theorem smooth_of_mem_smoothForms (v : (sec (isMatched_triv W F) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) 0) (hv : D 0 v ∈ smoothForms W F hℓ) :
    ∃ s : LinearMap.ker (jump W F), ∀ y, sev (isMatched_triv W F) (hℓ.trans (Nat.le_succ ℓ)) 0 y v = s.1.1 y := by
  have h1 := mem_maps.1 (sev_mem (isMatched_triv W F) v).1
  have h2 : IsSmoothF W ((triv W F).dbar fun z => sev (isMatched_triv W F) (hℓ.trans (Nat.le_succ ℓ)) 0 z v) := by
    have h3 : IsSmoothF W fun y => (triv W F).ev hℓ 0 y (D 0 v) := hv
    simp only [hD, cr_zero] at h3; exact h3
  have h4 := smooth_of_dbar h1.1 (fun z hz => mdiff_sev _ hℓ _ 0 v hz) h2
  exact ⟨⟨⟨_, mem_gS_sec.2 h4⟩, jump_eq_zero_iff.2 ⟨h1.2.1, h1.2.2.1⟩⟩, fun y => rfl⟩

include hD in
/-- The operators agree on the smooth functions. -/
theorem op_secMap {i : LinearMap.ker (jump W F) →ₗ[ℝ] (sec (isMatched_triv W F) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) 0}
    (hi : ∀ s y, sev (isMatched_triv W F) (hℓ.trans (Nat.le_succ ℓ)) 0 y (i s) = s.1.1 y) {j : (gF W F).frm →ₗ[ℝ] ((triv W F).sp ℓ hℓ) 0}
    (hj : ∀ θ y, (triv W F).ev hℓ 0 y (j θ) = toForm W θ.1 y) (s) : D 0 (i s) = j (closedOp W F s) := (triv W F).ev_inj fun y => by
  rw [hD, hj, cr_zero]
  simp only [hi]
  exact (congrFun (dbar_eq_toForm (W := W) s.1) y).symm

include hD in
/-- **The kernels agree**: each solution of `∂̄h = 0` which decays at the punctures is a holomorphic function on the closed surface with zeros at the punctures, and conversely. -/
theorem exists_kernel_equiv : ∃ e : LinearMap.ker (closedOp W F) ≃ₗ[ℝ] LinearMap.ker (D 0 : (sec (isMatched_triv W F) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) 0 →ₗ[ℝ] ((triv W F).sp ℓ hℓ) 0),
    ∀ s y, sev (isMatched_triv W F) (hℓ.trans (Nat.le_succ ℓ)) 0 y (e s).1 = s.1.1.1 y := by
  obtain ⟨i, hi, hi'⟩ := exists_secMap (W := W) (F := F) (ℓ := ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))
  obtain ⟨j, hj, hj', -⟩ := exists_formMap (W := W) (F := F) hℓ
  have hop := op_secMap hD hi' hj'
  let e₀ := (i ∘ₗ (LinearMap.ker (closedOp W F)).subtype).codRestrict (LinearMap.ker (D 0 : (sec (isMatched_triv W F) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) 0 →ₗ[ℝ] ((triv W F).sp ℓ hℓ) 0)) fun s =>
    (hop s.1).trans (by rw [show closedOp W F s.1 = 0 from s.2, map_zero])
  refine ⟨LinearEquiv.ofBijective e₀ ⟨fun s s' h => Subtype.ext (hi (congrArg Subtype.val h)), fun v => ?_⟩, fun s y => hi' s.1 y⟩
  have h0 : D 0 v.1 = 0 := v.2
  obtain ⟨s, hs⟩ := smooth_of_mem_smoothForms hD v.1 (by rw [h0]; exact zero_mem _)
  have h1 : i s = v.1 := sev_inj _ fun y => (hi' s y).trans (hs y).symm
  exact ⟨⟨s, hj (by rw [← hop, h1, h0, map_zero])⟩, Subtype.ext h1⟩

include hD in
/-- **The cokernel**: every form is `∂̄h` plus a smooth form on the closed surface. -/
theorem exists_split (w : ((triv W F).sp ℓ hℓ) 0) : ∃ v, ∃ η ∈ smoothForms W F hℓ, w = D 0 v + η := by
  have hE := (isAsymptotic_const W (frameMulI F) frameMulI_sq).exists_frame (isMatched_const W _ _) (isZeroOrder_zero _)
  have hF := ((isScFredholm_cr (isMatched_triv W F) (isZeroOrder_zero _) hℓ hE hD).2 0).1
  have := (Polyfold.IsFredholm.hasFiniteIndex hF).finite_coker
  obtain ⟨-, ⟨v, rfl⟩, η, hη, e⟩ := sup_range_eq_top_of_dense hF.isClosed_range (dense_smoothForms (W := W) (F := F) hℓ) w
  exact ⟨v, η, hη, e⟩

include hD in
/-- **`∂̄` over the punctured surface and `∂̄` over the closed surface with zeros at the punctures have the same index**, on every level. -/
theorem index_eq_closedOp (m : ℕ) : (D m).IsFredholm ∧ HasFiniteIndex (closedOp W F) ∧ fredholmIndex (D m) = linIndex (closedOp W F) := by
  have hE := (isAsymptotic_const W (frameMulI F) frameMulI_sq).exists_frame (isMatched_const W _ _) (isZeroOrder_zero _)
  have hF := (isScFredholm_cr (isMatched_triv W F) (isZeroOrder_zero _) hℓ hE hD).2
  obtain ⟨i, hi, hi'⟩ := exists_secMap (W := W) (F := F) (ℓ := ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))
  obtain ⟨j, hj, hj', hjr⟩ := exists_formMap (W := W) (F := F) hℓ
  let D₀ : (sec (isMatched_triv W F) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) 0 →ₗ[ℝ] ((triv W F).sp ℓ hℓ) 0 := D 0
  have hcomm : ∀ s, D₀ (i s) = j (closedOp W F s) := op_secMap hD hi' hj'
  have hsurj : ∀ b, ∃ a b', b = D₀ a + j b' := fun b => by
    obtain ⟨v, η, hη, e⟩ := exists_split hD b
    rw [← hjr] at hη
    obtain ⟨b', rfl⟩ := hη
    exact ⟨v, b', e⟩
  let R₀ : (LinearMap.range j).comap D₀ →ₗ[ℝ] (Fin 0 → ℝ) := 0
  have hR₀ : Surjective R₀ := fun v => ⟨0, Subsingleton.elim _ _⟩
  have hk₀ : ∀ a, R₀ a = 0 ↔ ∃ a', i a' = a := fun a => ⟨fun _ => by
    obtain ⟨s, hs⟩ := smooth_of_mem_smoothForms hD a.1 (hjr ▸ a.2)
    exact ⟨s, sev_inj _ fun y => (hi' s y).trans (hs y).symm⟩, fun _ => rfl⟩
  have f0 : HasFiniteIndex D₀ := Polyfold.IsFredholm.hasFiniteIndex (hF 0).1
  have f1 := (hasFiniteIndex_extend_iff hj hsurj hi hcomm R₀ hR₀ hk₀).1 f0
  have e1 := linIndex_extend hj hsurj hi hcomm R₀ hR₀ hk₀ f1
  refine ⟨(hF m).1, f1, (hF m).2.trans ?_⟩
  change linIndex D₀ = _
  rw [e1]; simp

end Compare

/-! ## 3. The formula -/

lemma finite_D : W.D.Finite := X.finite_nodes.subset W.sub

/-- The index with the conditions and without them. -/
theorem linIndex_closedOp : HasFiniteIndex (closedOp W F) ∧ linIndex (closedOp W F) = 2 * (gS X F).index - (W.Γ.ncard + W.D.ncard) * finrank ℝ F := by
  classical
  have : Fintype W.Γ := W.finite.fintype
  have : Fintype W.D := (finite_D (W := W)).fintype
  have g1 : (gS X F).IsFinite := ((constSys_index (X := X.conn) (W := F) ∅).1 (finite_funSys X.conn)).1
  -- the operator on all functions
  have g2 : HasFiniteIndex (fullOp W F) ∧ linIndex (fullOp W F) = 2 * (gS X F).index := by
    have h1 := hasFiniteIndex_conj (D := ((gS X F).enlargeFrm (T' := ptsF W) (Finset.empty_subset _)).toLinearMap ∘ₗ (gS X F).D) (D' := (gS X F).D) (LinearEquiv.refl ℂ _)
      ((gS X F).enlargeFrm (T' := ptsF W) (Finset.empty_subset _)) (fun _ => rfl) g1
    obtain ⟨h2, h3⟩ := linIndex_restrictScalars (((gS X F).enlargeFrm (T' := ptsF W) (Finset.empty_subset _)).toLinearMap ∘ₗ (gS X F).D)
    exact ⟨h2.2 h1.1, h3.trans (congrArg _ h1.2)⟩
  let R₁ : (LinearMap.range (LinearMap.id : (gF W F).frm →ₗ[ℝ] (gF W F).frm)).comap (fullOp W F) →ₗ[ℝ] (W.Γ → F) × (W.D → F) := jump W F ∘ₗ Submodule.subtype _
  have hR₁ : Surjective R₁ := fun v => by
    obtain ⟨s, hs⟩ := jump_surjective v
    exact ⟨⟨s, ⟨_, rfl⟩⟩, hs⟩
  have hk₁ : ∀ a, R₁ a = 0 ↔ ∃ a' : LinearMap.ker (jump W F), (LinearMap.ker (jump W F)).subtype a' = a := fun a =>
    ⟨fun ha => ⟨⟨a.1, ha⟩, rfl⟩, fun ⟨a', ha'⟩ => by change jump W F a.1 = 0; rw [← ha']; exact a'.2⟩
  have hs₁ : ∀ b, ∃ a b', b = fullOp W F a + (LinearMap.id : (gF W F).frm →ₗ[ℝ] (gF W F).frm) b' := fun b => ⟨0, b, by rw [map_zero, zero_add]; rfl⟩
  have f1 := (hasFiniteIndex_extend_iff (D' := closedOp W F) (i := (LinearMap.ker (jump W F)).subtype) Function.injective_id hs₁ (Submodule.injective_subtype _) (fun _ => rfl) R₁ hR₁ hk₁).1 g2.1
  have e2 := linIndex_extend (D' := closedOp W F) (i := (LinearMap.ker (jump W F)).subtype) Function.injective_id hs₁ (Submodule.injective_subtype _) (fun _ => rfl) R₁ hR₁ hk₁ f1
  refine ⟨f1, ?_⟩
  have e5 : (finrank ℝ ((W.Γ → F) × (W.D → F)) : ℤ) = (W.Γ.ncard + W.D.ncard) * finrank ℝ F := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, smul_eq_mul, smul_eq_mul,
      Set.ncard_eq_toFinset_card', Set.toFinset_card, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    push_cast; ring
  rw [e5, g2.2] at e2
  linarith

section Formula

variable {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {D : ScOperator (sec (isMatched_triv W F) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((triv W F).sp ℓ hℓ)}

/-- **The index of `∂̄` on the trivial bundle over the punctured surface** from the index over the closed surface. -/
theorem index_closed (hD : ∀ m v y, (triv W F).ev hℓ m y (D m v) = (triv W F).cr 0 (fun z => sev (isMatched_triv W F) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (m : ℕ) :
    (D m).IsFredholm ∧ fredholmIndex (D m) = 2 * (gS X F).index - (W.Γ.ncard + W.D.ncard) * finrank ℝ F := by
  obtain ⟨h1, -, h2⟩ := index_eq_closedOp hD m
  exact ⟨h1, h2.trans linIndex_closedOp.2⟩

/-- **The index formula for the trivial bundle**: `dim_ℝ F · (1 + #N - g_a - #Γ - #D)`. -/
theorem index_triv (hD : ∀ m v y, (triv W F).ev hℓ m y (D m v) = (triv W F).cr 0 (fun z => sev (isMatched_triv W F) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (m : ℕ) :
    (D m).IsFredholm ∧ fredholmIndex (D m) = finrank ℝ F * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.Γ.ncard - W.D.ncard) := by
  obtain ⟨h1, h2⟩ := index_closed hD m
  refine ⟨h1, h2.trans ?_⟩
  have h3 : (gS X F).index = finrank ℂ F * (funSys X.conn).index := ((constSys_index (X := X.conn) (W := F) ∅).1 (finite_funSys X.conn)).2
  have h4 : (finrank ℝ F : ℤ) = 2 * finrank ℂ F := by rw [finrank_real_of_complex]; push_cast; ring
  rw [h3, index_funSys, h4]; ring

/-- **The index formula for `∂̄ + A`**, if the term of order zero `A` decays at the points with weights; for example if it vanishes near them. -/
theorem index_triv_of_decays {A : X.S → F →L[ℝ] E2 →L[ℝ] F} (hA : (triv W F).IsZeroOrder A) (hd : Decays W (0 - A))
    (hD : ∀ m v y, (triv W F).ev hℓ m y (D m v) = (triv W F).cr A (fun z => sev (isMatched_triv W F) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (m : ℕ) :
    (D m).IsFredholm ∧ fredholmIndex (D m) = finrank ℝ F * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.Γ.ncard - W.D.ncard) := by
  obtain ⟨D', hD'⟩ := exists_crOp (isMatched_triv W F) (isZeroOrder_zero _) hℓ
  obtain ⟨h1, h2⟩ := index_eq_of_decays (isMatched_triv W F) (isZeroOrder_zero _) hA hd (isAsymptotic_const W _ _) hD' hD m
  exact ⟨h1, h2.trans (index_triv hD' m).2⟩

end Formula

end SFT.EndSystem.EndBundle
