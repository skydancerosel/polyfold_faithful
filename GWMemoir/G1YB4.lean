import GWMemoir.G1YB3

/-!
# Slices for `SL₂(ℤ)` on the shapes, and the shapes of the glued tori `S_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (good
uniformizing families), §2.1 (the glued surfaces `S_a`, pp. 13–14) and Theorem 3.22 (properness),
for the smooth tori with one marked point and the glued tori at the self-node of `sphereNode`; the
conventions are those of `GWMemoir.G1YB1` and `GWMemoir.G1YB2`.

* **`g1yb_local`**: `τ, τ'` have neighbourhoods `U, V` such that `A U ∩ V ≠ ∅` only for `A τ = τ'`.
* **`G1ybIsSlice τ₀ D`**: `D` is open, contains `τ₀`, is invariant under the stabilizer `G` of
  `τ₀`, and `A D ∩ D ≠ ∅` only for `A ∈ G`.  **`g1yb_exists_slice`**: there are slices with compact
  closure inside any given neighbourhood of `τ₀`.
* `g1yb_re_le_max`: `Re(A τ) ≤ max(Re τ, 1/Re τ)`; **`g1yb_large`**: for `Re τ, Re τ' > 1`,
  `A τ = τ'` holds only for `A = ±(1 0; r 1)`.
* **`g1yb_sa_smul_eq`**: for `0 < |a|, |a'| < 1/2`, `A τ(a) = τ(a')` only for `a = a'`, `A = ±1`;
  `g1yb_saEquiv`, `g1yb_saSaEquiv`: the isomorphisms `S_a → T_{τ'}` and `S_a → S_{a'}` are the
  matrices `A` with `A τ(a) = τ'`, `A τ(a) = τ(a')`; **`g1yb_saSa_cases`**.
* **`g1yb_sa_exists`**: every shape with `Re τ` large is `τ(a)` up to `iℤ`.
* **`g1yb_finite_cover`**: for every `r > 0` finitely many slices `D' ⋐ D` such that every torus
  `T_τ` is isomorphic to `T_{τ'}` with `τ'` in one of the `D'`, or to `S_a` with `0 < |a| < r`.
* **`g1yb_proper`**: if `τ_k → τ`, `τ'_k → τ'` and `A_k τ_k = τ'_k`, then `A_k` is constant along
  a subsequence, with value `A`, `A τ = τ'`.  **`g1yb_sa_away`**, `g1yb_sa_away_seq`: for shapes
  `τ'` in a compact set there are no isomorphisms `S_a ≅ T_{τ'}` when `|a|` is small.
* **`g1yb_node_isClosed`**, `g1yb_node_isOpen`: the shapes of the tori isomorphic to some `S_a`,
  `0 < |a| ≤ r` (`< r`), form a closed (open) set.
* **`g1yb_locally_const`**: if `τ_x`, `τ'_x` and the multiplier `c(A_x, τ_x)` are continuous in `x`
  and `A_x τ_x = τ'_x`, then `A_x` is locally constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology MatrixGroups
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ
local notation "ℍ" => UpperHalfPlane

/-! ## 1. Slices -/

/-- **`τ, τ'` have neighbourhoods `U, V` with `A U ∩ V ≠ ∅` only for `A τ = τ'`.** -/
theorem g1yb_local (τ τ' : G1ybSh) :
    ∃ U ∈ 𝓝 τ, ∃ V ∈ 𝓝 τ', ∀ A : SL2, ∀ σ ∈ U, A • σ ∈ V → A • τ = τ' := by
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds τ
  obtain ⟨L, hL, hLn⟩ := exists_compact_mem_nhds τ'
  have hfin := g1yb_finite_meet hK hL
  have hsep : ∀ A : SL2, ∃ U ∈ 𝓝 τ, ∃ V ∈ 𝓝 τ', ∀ σ ∈ U, A • σ ∈ V → A • τ = τ' := fun A => by
    by_cases h : A • τ = τ'
    · exact ⟨univ, univ_mem, univ, univ_mem, fun _ _ _ => h⟩
    · obtain ⟨u, v, hu, hv, h1, h2, hd⟩ := t2_separation h
      refine ⟨(A • ·) ⁻¹' u, (continuous_const_smul A).continuousAt.preimage_mem_nhds
        (hu.mem_nhds h1), v, hv.mem_nhds h2, fun σ hσ hσ' => ?_⟩
      exact (hd.le_bot (⟨hσ, hσ'⟩ : A • σ ∈ u ∩ v)).elim
  choose U hU V hV hUV using hsep
  refine ⟨K ∩ ⋂ A ∈ {A : SL2 | ((A • ·) '' K ∩ L).Nonempty}, U A,
    inter_mem hKn ((biInter_mem hfin).2 fun A _ => hU A),
    L ∩ ⋂ A ∈ {A : SL2 | ((A • ·) '' K ∩ L).Nonempty}, V A,
    inter_mem hLn ((biInter_mem hfin).2 fun A _ => hV A), fun A σ hσ hσ' => ?_⟩
  have hA : A ∈ {A : SL2 | ((A • ·) '' K ∩ L).Nonempty} :=
    ⟨A • σ, ⟨σ, hσ.1, rfl⟩, hσ'.1⟩
  exact hUV A σ (mem_iInter₂.1 hσ.2 A hA) (mem_iInter₂.1 hσ'.2 A hA)

/-- **A slice at `τ₀`**: an open neighbourhood `D` of `τ₀`, invariant under the stabilizer `G` of
`τ₀`, with `A D ∩ D ≠ ∅` only for `A ∈ G`. -/
structure G1ybIsSlice (τ₀ : G1ybSh) (D : Set G1ybSh) : Prop where
  isOpen : IsOpen D
  mem : τ₀ ∈ D
  inv : ∀ A : SL2, A • τ₀ = τ₀ → ∀ τ ∈ D, A • τ ∈ D
  sep : ∀ A : SL2, ∀ τ ∈ D, A • τ ∈ D → A • τ₀ = τ₀

/-- `A D = D` for `A` in the stabilizer. -/
lemma G1ybIsSlice.smul_mem_iff {τ₀ : G1ybSh} {D : Set G1ybSh} (h : G1ybIsSlice τ₀ D) {A : SL2}
    (hA : A • τ₀ = τ₀) (τ : G1ybSh) : A • τ ∈ D ↔ τ ∈ D := by
  refine ⟨fun hτ => ?_, h.inv A hA τ⟩
  have := h.inv A⁻¹ (by rw [inv_smul_eq_iff, hA]) _ hτ
  rwa [inv_smul_smul] at this

/-- An isomorphism between tori with shapes in a slice is given by an element of `G`. -/
lemma G1ybIsSlice.mat_mem {τ₀ : G1ybSh} {D : Set G1ybSh} (h : G1ybIsSlice τ₀ D)
    {τ τ' : G1ybSh} (hτ : τ ∈ D) (hτ' : τ' ∈ D) (f : (g1yb_surf τ).Iso (g1yb_surf τ')) :
    g1yb_mat f ∈ MulAction.stabilizer SL2 τ₀ :=
  h.sep _ τ hτ (by rw [g1yb_mat_smul]; exact hτ')

/-- **Slices exist inside every neighbourhood of `τ₀`**, with compact closure in it. -/
theorem g1yb_exists_slice (τ₀ : G1ybSh) {W : Set G1ybSh} (hW : W ∈ 𝓝 τ₀) :
    ∃ D, G1ybIsSlice τ₀ D ∧ IsCompact (closure D) ∧ closure D ⊆ W := by
  obtain ⟨U, hU, V, hV, hUV⟩ := g1yb_local τ₀ τ₀
  obtain ⟨K, hK, hKW, hKc⟩ := LocallyCompactSpace.local_compact_nhds τ₀ W hW
  set D₀ := interior (K ∩ (U ∩ V)) with hD₀
  have hD₀o : IsOpen D₀ := isOpen_interior
  have hτD₀ : τ₀ ∈ D₀ := mem_interior_iff_mem_nhds.2 (inter_mem hK (inter_mem hU hV))
  set D : Set G1ybSh := {τ | ∀ g ∈ {A : SL2 | A • τ₀ = τ₀}, g • τ ∈ D₀} with hD
  have hDo : IsOpen D := by
    have : D = ⋂ g ∈ {A : SL2 | A • τ₀ = τ₀}, (g • ·) ⁻¹' D₀ :=
      Set.ext fun τ => by simp only [hD, mem_iInter, mem_preimage]; rfl
    rw [this]
    exact (g1yb_finite_smul_eq τ₀ τ₀).isOpen_biInter fun g _ =>
      hD₀o.preimage (continuous_const_smul g)
  have hsub : D ⊆ D₀ := fun τ hτ => by
    have h1 := hτ 1 (one_smul SL2 τ₀)
    rwa [one_smul] at h1
  have hint : D₀ ⊆ K ∩ (U ∩ V) := interior_subset
  have hDK : closure D ⊆ K := closure_minimal (fun τ hτ => (hint (hsub hτ)).1) hKc.isClosed
  refine ⟨D, ⟨hDo, fun g hg => ?_, fun A hA τ hτ g hg => ?_, fun A τ hτ hτ' => ?_⟩,
    hKc.of_isClosed_subset isClosed_closure hDK, hDK.trans hKW⟩
  · rw [show g • τ₀ = τ₀ from hg]
    exact hτD₀
  · rw [← mul_smul]
    refine hτ (g * A) ?_
    change (g * A) • τ₀ = τ₀
    rw [mul_smul, hA]
    exact hg
  · exact hUV A τ (hint (hsub hτ)).2.1 (hint (hsub hτ')).2.2

/-! ## 2. Large shapes -/

lemma g1yb_norm_c (A : SL2) (τ : G1ybSh) : ‖g1yb_c A τ‖ = ‖g1yb_den A τ.1‖⁻¹ := norm_inv _

/-- For `q ≠ 0`, `Re(A τ) ≤ 1 / Re τ`. -/
lemma g1yb_re_le_inv {A : SL2} (hq : A.1 0 1 ≠ 0) (τ : G1ybSh) :
    (A • τ).1.re ≤ (τ.1.re)⁻¹ := by
  have ht := τ.2
  have h1 : τ.1.re ≤ ‖g1yb_den A τ.1‖ := by
    have h2 := Complex.abs_im_le_norm (g1yb_den A τ.1)
    rw [g1yb_den_im, abs_mul, abs_of_pos ht] at h2
    have h3 : (1 : ℝ) ≤ |(A.1 0 1 : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hq
    exact (le_mul_of_one_le_left ht.le h3).trans h2
  rw [g1yb_act_re, g1yb_norm_c]
  have h4 : ‖g1yb_den A τ.1‖⁻¹ ≤ (τ.1.re)⁻¹ := inv_anti₀ ht h1
  calc ‖g1yb_den A τ.1‖⁻¹ ^ 2 * τ.1.re ≤ (τ.1.re)⁻¹ ^ 2 * τ.1.re := by gcongr
    _ = (τ.1.re)⁻¹ := by field_simp

/-- For `q = 0`: `A = ±(1 0; r 1)`, and `A τ = τ - p r i`. -/
lemma g1yb_of_q_zero {A : SL2} (hq : A.1 0 1 = 0) (τ : G1ybSh) :
    (A.1 0 0 = 1 ∧ A.1 1 1 = 1 ∨ A.1 0 0 = -1 ∧ A.1 1 1 = -1) ∧
      (A • τ).1 = τ.1 - ((A.1 0 0 * A.1 1 0 : ℤ) : ℂ) * Complex.I := by
  have hd := g1yb_det A
  rw [hq, zero_mul, sub_zero] at hd
  have hps := Int.eq_one_or_neg_one_of_mul_eq_one' hd
  refine ⟨hps, ?_⟩
  rw [g1yb_act_val, g1yb_actC, g1yb_den, hq]
  rcases hps with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> push_cast <;> field_simp <;> ring

/-- **`Re(A τ) ≤ max(Re τ, 1/Re τ)`.** -/
theorem g1yb_re_le_max (A : SL2) (τ : G1ybSh) : (A • τ).1.re ≤ max τ.1.re (τ.1.re)⁻¹ := by
  by_cases hq : A.1 0 1 = 0
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    rw [(g1yb_of_q_zero hq τ).2]
    simp
  · exact (g1yb_re_le_inv hq τ).trans (le_max_right _ _)

/-- **For `Re τ > 1` and `Re(A τ) > 1`: `q = 0`.** -/
theorem g1yb_large {A : SL2} {τ : G1ybSh} (h1 : 1 < τ.1.re) (h2 : 1 < (A • τ).1.re) :
    A.1 0 1 = 0 := by
  by_contra hq
  have := g1yb_re_le_inv hq τ
  have := inv_lt_one_of_one_lt₀ h1
  linarith

/-- The matrix `(1 0; -m 1)`. -/
def g1yb_tr (m : ℤ) : SL2 := ⟨!![1, 0; -m, 1], by rw [Matrix.det_fin_two_of]; ring⟩

/-- **`(1 0; -m 1) τ = τ + m i`.** -/
theorem g1yb_tr_smul (m : ℤ) (τ : G1ybSh) :
    (g1yb_tr m • τ).1 = τ.1 + (m : ℂ) * Complex.I := by
  rw [(g1yb_of_q_zero (A := g1yb_tr m) rfl τ).2]
  change τ.1 - ((1 * -m : ℤ) : ℂ) * Complex.I = _
  push_cast
  ring

lemma g1yb_eq_of_entries {A B : SL2} (h00 : A.1 0 0 = B.1 0 0) (h01 : A.1 0 1 = B.1 0 1)
    (h10 : A.1 1 0 = B.1 1 0) (h11 : A.1 1 1 = B.1 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h00, h01, h10, h11]

/-- **For `Re τ > 1` the stabilizer is `{1, -1}`.** -/
theorem g1yb_large_stab {A : SL2} {τ : G1ybSh} (h1 : 1 < τ.1.re) (h : A • τ = τ) :
    A = 1 ∨ A = -1 := by
  have hq := g1yb_large h1 (by rwa [h])
  obtain ⟨hps, he⟩ := g1yb_of_q_zero hq τ
  rw [h] at he
  have h0 : ((A.1 0 0 * A.1 1 0 : ℤ) : ℂ) * Complex.I = 0 := by linear_combination he
  have h0' : A.1 0 0 * A.1 1 0 = 0 := by
    exact_mod_cast (mul_eq_zero.1 h0).resolve_right Complex.I_ne_zero
  rcases hps with ⟨hp, hs⟩ | ⟨hp, hs⟩
  · left
    exact g1yb_eq_of_entries hp hq (by rw [hp, one_mul] at h0'; exact h0') hs
  · right
    refine g1yb_eq_of_entries hp hq ?_ hs
    have : A.1 1 0 = 0 := by rw [hp] at h0'; linarith
    exact this

/-! ## 3. The glued tori `S_a` -/

section Sa

variable {a a' : ℂ}

lemma g1yb_sa_one_lt (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : 1 < (g1yb_sa a).1.re :=
  gwIsoF_one_lt_L ha0 ha

/-- **For `0 < |a|, |a'| < 1/2`, `A τ(a) = τ(a')` holds only for `a = a'` and `A = ±1`.** -/
theorem g1yb_sa_smul_eq (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (ha0' : a' ≠ 0) (ha' : ‖a'‖ < 1 / 2)
    {A : SL2} (h : A • g1yb_sa a = g1yb_sa a') : a = a' ∧ (A = 1 ∨ A = -1) := by
  have h1 := g1yb_sa_one_lt ha0 ha
  have h2 := g1yb_sa_one_lt ha0' ha'
  have hq := g1yb_large h1 (by rwa [h])
  have he := (g1yb_of_q_zero hq (g1yb_sa a)).2
  rw [h] at he
  have e1 := congrArg Complex.re he
  have e2 := congrArg Complex.im he
  rw [Complex.sub_re, g1yb_sa_re ha0 ha, g1yb_sa_re ha0' ha'] at e1
  rw [Complex.sub_im, g1yb_sa_im, g1yb_sa_im] at e2
  simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, mul_one, add_zero] at e1 e2
  have hh : a = a' := gwIsoF_param_inj (by linarith) ⟨A.1 0 0 * A.1 1 0, by linarith⟩
  subst hh
  exact ⟨rfl, g1yb_large_stab h1 h⟩

/-- **The isomorphisms `S_a → T_{τ'}` are the matrices `A` with `A τ(a) = τ'`.** -/
def g1yb_saEquiv (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (τ' : G1ybSh) :
    {A : SL2 // A • g1yb_sa a = τ'} ≃ (gwIsoT_surf ha0 ha).Iso (g1yb_surf τ') :=
  (g1yb_isoEquiv (g1yb_sa a) τ').trans
    { toFun := fun f => (g1yb_isoSa ha0 ha).trans f
      invFun := fun f => (g1yb_isoSa ha0 ha).symm.trans f
      left_inv := fun f => NodalSurface.Iso.ext fun x =>
        congrArg f.φ ((g1yb_isoSa ha0 ha).φ.apply_symm_apply x)
      right_inv := fun f => NodalSurface.Iso.ext fun x =>
        congrArg f.φ ((g1yb_isoSa ha0 ha).φ.symm_apply_apply x) }

lemma g1yb_saEquiv_apply (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (τ' : G1ybSh)
    (A : {A : SL2 // A • g1yb_sa a = τ'}) :
    g1yb_saEquiv ha0 ha τ' A = (g1yb_isoSa ha0 ha).trans (g1yb_iso A.1 A.2) := rfl

/-- **The isomorphisms `S_a → S_{a'}` are the matrices `A` with `A τ(a) = τ(a')`.** -/
def g1yb_saSaEquiv (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (ha0' : a' ≠ 0) (ha' : ‖a'‖ < 1 / 2) :
    {A : SL2 // A • g1yb_sa a = g1yb_sa a'} ≃
      (gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0' ha') :=
  (g1yb_saEquiv ha0 ha (g1yb_sa a')).trans
    { toFun := fun f => f.trans (g1yb_isoSa ha0' ha').symm
      invFun := fun f => f.trans (g1yb_isoSa ha0' ha')
      left_inv := fun f => NodalSurface.Iso.ext fun x =>
        (g1yb_isoSa ha0' ha').φ.apply_symm_apply (f.φ x)
      right_inv := fun f => NodalSurface.Iso.ext fun x =>
        (g1yb_isoSa ha0' ha').φ.symm_apply_apply (f.φ x) }

/-- `Φ_{a'}(f x) = A Φ_a(x)` for the isomorphism `f : S_a → S_{a'}` of the matrix `A`. -/
lemma g1yb_saSaEquiv_apply (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (ha0' : a' ≠ 0) (ha' : ‖a'‖ < 1 / 2)
    (A : {A : SL2 // A • g1yb_sa a = g1yb_sa a'}) (x : gwIsoT_Sa a) :
    (gwIsoT_Phi a' ((g1yb_saSaEquiv ha0 ha ha0' ha' A).φ x) : UnitAddCircle × UnitAddCircle) =
      g1yb_sl A.1 (gwIsoT_Phi a x) :=
  (g1yb_isoSa ha0' ha').φ.apply_symm_apply
    ((g1yb_saEquiv ha0 ha (g1yb_sa a') A).φ x)

/-- **`S_a ≅ S_{a'}` only for `a = a'`, and then only by `±1`.** -/
theorem g1yb_saSa_cases (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (ha0' : a' ≠ 0) (ha' : ‖a'‖ < 1 / 2)
    (f : (gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0' ha')) :
    a = a' ∧ (((g1yb_saSaEquiv ha0 ha ha0' ha').symm f).1 = 1 ∨
      ((g1yb_saSaEquiv ha0 ha ha0' ha').symm f).1 = -1) :=
  g1yb_sa_smul_eq ha0 ha ha0' ha' ((g1yb_saSaEquiv ha0 ha ha0' ha').symm f).2

/-- The shape of the deformed torus `(S_a, j(b))` is `τ(a) + b`, `|b| < 1/4`. -/
lemma g1yb_ofP_O (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {b : ℂ} (hb : ‖b‖ < 1 / 4) :
    (g1yb_ofP (gwIsoO_P a b)).1 = (g1yb_sa a).1 + b := by
  apply Complex.ext
  · rw [Complex.add_re, g1yb_sa_re ha0 ha]
    exact gwIsoO_P_L ha0 ha hb
  · rfl

/-! ### Shapes with large real part -/

lemma g1yb_profile_lt {x y : ℝ} (hx : 0 < x) (h : x < y) : expProfile y < expProfile x := by
  unfold expProfile
  have := Real.exp_lt_exp.2 (inv_strictAnti₀ hx h)
  linarith

/-- **Every shape with `Re τ ≥ φ(r) + 2` is `τ(a) - m i` for some `0 < |a| ≤ r`**
(`0 < r < 1/2`). -/
theorem g1yb_sa_exists {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 2) {τ : G1ybSh}
    (h : expProfile r + 2 ≤ τ.1.re) :
    ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ ≤ r ∧ ∃ m : ℤ, g1yb_tr m • τ = g1yb_sa a := by
  set y := τ.1.re - 2 + Real.exp 1 with hy
  have hy1 : Real.exp r⁻¹ ≤ y := by unfold expProfile at h; rw [hy]; linarith
  have hy0 : 0 < y := (Real.exp_pos _).trans_le hy1
  have hlog : r⁻¹ ≤ Real.log y := (Real.le_log_iff_exp_le hy0).2 hy1
  have hlog0 : 0 < Real.log y := (inv_pos.2 hr).trans_le hlog
  set x := (Real.log y)⁻¹ with hx
  have hx0 : 0 < x := inv_pos.2 hlog0
  have hxr : x ≤ r := by rw [hx]; exact inv_le_of_inv_le₀ hr hlog
  set u : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (τ.1.im : ℂ)) with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, show -2 * (Real.pi : ℂ) * Complex.I * (τ.1.im : ℂ) =
      ((-2 * Real.pi * τ.1.im : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  set a : ℂ := (x : ℂ) * u with ha
  have han : ‖a‖ = x := by
    rw [ha, norm_mul, hun, mul_one, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have ha0 : a ≠ 0 := norm_pos_iff.1 (by rw [han]; exact hx0)
  have haL : glLength a = τ.1.re - 2 := by
    unfold glLength expProfile
    rw [han, hx, inv_inv, Real.exp_log hy0, hy]
    ring
  have hs := glTwist_spec a
  rw [han] at hs
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hs' : u = Complex.exp (-2 * Real.pi * Complex.I * (glTwist a : ℂ)) :=
    mul_left_cancel₀ hxC (ha.symm.trans hs)
  rw [hu, Complex.exp_eq_exp_iff_exists_int] at hs'
  obtain ⟨n, hn⟩ := hs'
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have htw : (glTwist a : ℂ) = (τ.1.im : ℂ) + n := by
    refine mul_left_cancel₀ hpi ?_
    linear_combination hn
  have htw' : glTwist a = τ.1.im + n := by exact_mod_cast htw
  refine ⟨a, ha0, han ▸ hxr, n, G1ybSh.ext ?_⟩
  rw [g1yb_tr_smul]
  apply Complex.ext
  · rw [g1yb_sa_re ha0 (by rw [han]; linarith), haL]
    simp
  · rw [g1yb_sa_im, htw']
    simp

/-- The tori isomorphic to some `S_a`, `0 < |a| ≤ r`, in terms of `Re`. -/
theorem g1yb_node_iff {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 2) (τ : G1ybSh) :
    (∃ a : ℂ, a ≠ 0 ∧ ‖a‖ ≤ r ∧ ∃ A : SL2, A • τ = g1yb_sa a) ↔
      ∃ A : SL2, expProfile r + 2 ≤ (A • τ).1.re := by
  constructor
  · rintro ⟨a, ha0, har, A, hA⟩
    refine ⟨A, ?_⟩
    rw [hA, g1yb_sa_re ha0 (by linarith)]
    have : expProfile r ≤ expProfile ‖a‖ := by
      rcases har.lt_or_eq with h | h
      · exact (g1yb_profile_lt (norm_pos_iff.2 ha0) h).le
      · rw [h]
    unfold glLength
    linarith
  · rintro ⟨A, hA⟩
    obtain ⟨a, ha0, har, m, hm⟩ := g1yb_sa_exists hr hr2 hA
    exact ⟨a, ha0, har, g1yb_tr m * A, by rw [mul_smul, hm]⟩

/-- The same for `0 < |a| < r`. -/
theorem g1yb_node_iff' {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 2) (τ : G1ybSh) :
    (∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < r ∧ ∃ A : SL2, A • τ = g1yb_sa a) ↔
      ∃ A : SL2, expProfile r + 2 < (A • τ).1.re := by
  constructor
  · rintro ⟨a, ha0, har, A, hA⟩
    refine ⟨A, ?_⟩
    rw [hA, g1yb_sa_re ha0 (by linarith)]
    have := g1yb_profile_lt (norm_pos_iff.2 ha0) har
    unfold glLength
    linarith
  · rintro ⟨A, hA⟩
    obtain ⟨a, ha0, har, m, hm⟩ := g1yb_sa_exists hr hr2 hA.le
    refine ⟨a, ha0, lt_of_le_of_ne har fun h => ?_, g1yb_tr m * A, by rw [mul_smul, hm]⟩
    have h1 := congrArg (fun σ : G1ybSh => σ.1.re) hm
    simp only [g1yb_tr_smul] at h1
    rw [g1yb_sa_re ha0 (by linarith), glLength, h] at h1
    simp at h1
    linarith

/-- `T_τ ≅ S_a` in terms of `SL₂(ℤ)`. -/
lemma g1yb_nonempty_sa_iff (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (τ : G1ybSh) :
    Nonempty ((g1yb_surf τ).Iso (gwIsoT_surf ha0 ha)) ↔ ∃ A : SL2, A • τ = g1yb_sa a := by
  rw [← g1yb_nonempty_iso_iff]
  exact ⟨fun ⟨f⟩ => ⟨f.trans (g1yb_isoSa ha0 ha)⟩, fun ⟨f⟩ => ⟨f.trans (g1yb_isoSa ha0 ha).symm⟩⟩

end Sa

/-! ## 4. Finitely many slices -/

/-- **Reduction**: finitely many neighbourhoods `N_{τ₀}` and the glued tori `S_a`, `0 < |a| < r`,
contain all tori up to isomorphism. -/
theorem g1yb_finite_nhds {r : ℝ} (hr : 0 < r) {N : G1ybSh → Set G1ybSh}
    (hN : ∀ τ, N τ ∈ 𝓝 τ) :
    ∃ s : Finset G1ybSh, ∀ τ, (∃ τ₀ ∈ s, ∃ A : SL2, A • τ ∈ N τ₀) ∨
      ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < 1 / 2 ∧ ‖a‖ < r ∧ ∃ A : SL2, A • τ = g1yb_sa a := by
  set ρ := min (r / 2) (1 / 4) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρr : ρ ≤ r / 2 := min_le_left _ _
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  have hK := (ModularGroup.isCompact_truncatedFundamentalDomain (expProfile ρ + 2)).image
    g1yb_toH.symm.continuous
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover N fun τ _ => hN τ
  refine ⟨s, fun τ => ?_⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd (g1yb_toH τ)
  obtain ⟨A, rfl⟩ := g1yb_sw.surjective g
  rw [← g1yb_toH_smul] at hg
  by_cases hle : (g1yb_toH (A • τ)).im ≤ expProfile ρ + 2
  · left
    have : A • τ ∈ g1yb_toH.symm '' ModularGroup.truncatedFundamentalDomain (expProfile ρ + 2) :=
      ⟨g1yb_toH (A • τ), ⟨hg, hle⟩, g1yb_toH.symm_apply_apply _⟩
    obtain ⟨τ₀, h0, h1⟩ := mem_iUnion₂.1 (hs this)
    exact ⟨τ₀, h0, A, h1⟩
  · right
    rw [g1yb_toH_im] at hle
    obtain ⟨a, ha0, har, m, hm⟩ := g1yb_sa_exists hρ0 (by linarith) (not_le.1 hle).le
    exact ⟨a, ha0, by linarith, by linarith, g1yb_tr m * A, by rw [mul_smul, hm]⟩

/-- **Finitely many slices**: for every `r > 0` there are finitely many shapes `τ₀` with slices
`D'(τ₀) ⋐ D(τ₀)` such that every torus `T_τ` is isomorphic to a `T_{τ'}` with `τ'` in one of the
`D'(τ₀)`, or to a glued torus `S_a` with `0 < |a| < r`. -/
theorem g1yb_finite_cover {r : ℝ} (hr : 0 < r) :
    ∃ (s : Finset G1ybSh) (D D' : G1ybSh → Set G1ybSh),
      (∀ τ₀, G1ybIsSlice τ₀ (D τ₀) ∧ G1ybIsSlice τ₀ (D' τ₀) ∧ IsCompact (closure (D τ₀)) ∧
        IsCompact (closure (D' τ₀)) ∧ closure (D' τ₀) ⊆ D τ₀) ∧
      ∀ τ, (∃ τ₀ ∈ s, ∃ τ' ∈ D' τ₀, Nonempty ((g1yb_surf τ).Iso (g1yb_surf τ'))) ∨
        ∃ (a : ℂ) (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2), ‖a‖ < r ∧
          Nonempty ((g1yb_surf τ).Iso (gwIsoT_surf h0 h)) := by
  choose D hD hDc _ using fun τ₀ => g1yb_exists_slice τ₀ (univ_mem (f := 𝓝 τ₀))
  choose D' hD' hDc' hsub using fun τ₀ =>
    g1yb_exists_slice τ₀ ((hD τ₀).isOpen.mem_nhds (hD τ₀).mem)
  obtain ⟨s, hs⟩ := g1yb_finite_nhds hr fun τ => (hD' τ).isOpen.mem_nhds (hD' τ).mem
  refine ⟨s, D, D', fun τ₀ => ⟨hD τ₀, hD' τ₀, hDc τ₀, hDc' τ₀, hsub τ₀⟩, fun τ => ?_⟩
  rcases hs τ with ⟨τ₀, h0, A, hA⟩ | ⟨a, h0, h, har, hA⟩
  · exact Or.inl ⟨τ₀, h0, A • τ, hA, ⟨g1yb_iso A rfl⟩⟩
  · exact Or.inr ⟨a, h0, h, har, (g1yb_nonempty_sa_iff h0 h τ).2 hA⟩

/-! ## 5. Properness on the shapes -/

/-- **Properness**: if `τ_k → τ`, `τ'_k → τ'` and `A_k τ_k = τ'_k`, then `A_k` takes one value `A`
along a subsequence, and `A τ = τ'`. -/
theorem g1yb_proper {t t' : ℕ → G1ybSh} {τ τ' : G1ybSh} {A : ℕ → SL2}
    (ht : Tendsto t atTop (𝓝 τ)) (ht' : Tendsto t' atTop (𝓝 τ'))
    (h : ∀ k, A k • t k = t' k) :
    ∃ B : SL2, B • τ = τ' ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, A (φ k) = B := by
  obtain ⟨U, hU, V, hV, hUV⟩ := g1yb_local τ τ'
  have hev : ∀ᶠ k in atTop, A k ∈ {A : SL2 | A • τ = τ'} := by
    filter_upwards [ht hU, ht' hV] with k h1 h2
    exact hUV (A k) (t k) h1 (by rw [h]; exact h2)
  have hfr : ∃ B ∈ {A : SL2 | A • τ = τ'}, ∃ᶠ k in atTop, A k = B := by
    by_contra hc
    push Not at hc
    have := (g1yb_finite_smul_eq τ τ').eventually_all.2 fun B hB => hc B hB
    obtain ⟨k, h1, h2⟩ := (hev.and this).exists
    exact h2 (A k) h1 rfl
  obtain ⟨B, hB, hf⟩ := hfr
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hf
  exact ⟨B, hB, φ, hφ, hφ'⟩

/-- The same for isomorphisms `f_k : T_{τ_k} → T_{τ'_k}`: along a subsequence they are the same
linear map `B` of `S¹ × S¹`, which is an isomorphism `T_τ → T_{τ'}`. -/
theorem g1yb_proper_iso {t t' : ℕ → G1ybSh} {τ τ' : G1ybSh}
    (f : ∀ k, (g1yb_surf (t k)).Iso (g1yb_surf (t' k)))
    (ht : Tendsto t atTop (𝓝 τ)) (ht' : Tendsto t' atTop (𝓝 τ')) :
    ∃ g : (g1yb_surf τ).Iso (g1yb_surf τ'), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ k, g1yb_mat (f (φ k)) = g1yb_mat g) ∧
      Tendsto (fun k => g1yb_mult (f (φ k))) atTop (𝓝 (g1yb_mult g)) := by
  obtain ⟨B, hB, φ, hφ, hA⟩ := g1yb_proper ht ht' fun k => g1yb_mat_smul (f k)
  refine ⟨g1yb_iso B hB, φ, hφ, fun k => by rw [hA, g1yb_mat_iso], ?_⟩
  rw [g1yb_mult_iso]
  have := ((g1yb_c_continuous B).tendsto τ).comp (ht.comp hφ.tendsto_atTop)
  refine this.congr fun k => ?_
  change g1yb_c B (t (φ k)) = g1yb_c (g1yb_mat (f (φ k))) (t (φ k))
  rw [hA]

/-- **`S_a` is away from a compact set of shapes for `|a|` small.** -/
theorem g1yb_sa_away {K : Set G1ybSh} (hK : IsCompact K) :
    ∃ r > 0, r ≤ 1 / 2 ∧ ∀ (a : ℂ) (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2), ‖a‖ < r → ∀ τ' ∈ K,
      IsEmpty ((gwIsoT_surf h0 h).Iso (g1yb_surf τ')) := by
  have hc : Continuous fun τ : G1ybSh => max τ.1.re (τ.1.re)⁻¹ :=
    (Complex.continuous_re.comp g1yb_continuous_val).max
      ((Complex.continuous_re.comp g1yb_continuous_val).inv₀ fun τ => τ.2.ne')
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc.continuousOn
  set M' := max M 0
  have hM0 : 0 ≤ M' := le_max_right _ _
  refine ⟨min (1 / 2) (M' + 1)⁻¹, lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun a h0 h har τ' hτ' => ⟨fun f => ?_⟩⟩
  obtain ⟨A, hA⟩ := (g1yb_nonempty_sa_iff h0 h τ').1 ⟨f.symm⟩
  have h1 := g1yb_re_le_max A τ'
  have h2 : max τ'.1.re (τ'.1.re)⁻¹ ≤ M' := (hM ⟨τ', hτ', rfl⟩).trans (le_max_left _ _)
  rw [hA, g1yb_sa_re h0 h] at h1
  have h3 : M' + 1 < ‖a‖⁻¹ :=
    (lt_inv_comm₀ (norm_pos_iff.2 h0) (by positivity)).1 (har.trans_le (min_le_right _ _))
  have h4 := Real.add_one_le_exp ‖a‖⁻¹
  have h5 := Real.exp_one_lt_three
  unfold glLength expProfile at h1
  linarith

/-- **For `a_k → 0` and `τ'_k` in a compact set of shapes there are no isomorphisms
`S_{a_k} ≅ T_{τ'_k}` for `k` large.** -/
theorem g1yb_sa_away_seq {K : Set G1ybSh} (hK : IsCompact K) {a : ℕ → ℂ} (h0 : ∀ k, a k ≠ 0)
    (h : ∀ k, ‖a k‖ < 1 / 2) (ha : Tendsto a atTop (𝓝 0)) {t' : ℕ → G1ybSh}
    (ht' : ∀ k, t' k ∈ K) :
    ∀ᶠ k in atTop, IsEmpty ((gwIsoT_surf (h0 k) (h k)).Iso (g1yb_surf (t' k))) := by
  obtain ⟨r, hr, -, H⟩ := g1yb_sa_away hK
  have : ∀ᶠ k in atTop, ‖a k‖ < r := by
    have := ha.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds hr)
  filter_upwards [this] with k hk
  exact H _ (h0 k) (h k) hk _ (ht' k)

/-- **The shapes of the tori isomorphic to some `S_a`, `0 < |a| ≤ r`, form a closed set.** -/
theorem g1yb_node_isClosed {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 2) :
    IsClosed {τ : G1ybSh | ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ ≤ r ∧ ∃ A : SL2, A • τ = g1yb_sa a} := by
  have hset : {τ : G1ybSh | ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ ≤ r ∧ ∃ A : SL2, A • τ = g1yb_sa a} =
      {τ : G1ybSh | ∃ A : SL2, expProfile r + 2 ≤ (A • τ).1.re} :=
    Set.ext fun τ => g1yb_node_iff hr hr2 τ
  rw [hset]
  refine isClosed_of_closure_subset fun τ hτ => ?_
  obtain ⟨t, ht, htτ⟩ := mem_closure_iff_seq_limit.1 hτ
  choose A hA using ht
  set M := max τ.1.re (τ.1.re)⁻¹ + 1
  have hc : Continuous fun τ : G1ybSh => max τ.1.re (τ.1.re)⁻¹ :=
    (Complex.continuous_re.comp g1yb_continuous_val).max
      ((Complex.continuous_re.comp g1yb_continuous_val).inv₀ fun τ => τ.2.ne')
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (((hc.tendsto τ).comp htτ).eventually (gt_mem_nhds (lt_add_one _)))
  -- translate by integers so that the imaginary parts lie in `[0, 1]`
  let B : ℕ → SL2 := fun n => g1yb_tr (-⌊(A (n + n₀) • t (n + n₀)).1.im⌋) * A (n + n₀)
  have hB : ∀ n, (B n • t (n + n₀)).1 = (A (n + n₀) • t (n + n₀)).1 +
      ((-⌊(A (n + n₀) • t (n + n₀)).1.im⌋ : ℤ) : ℂ) * Complex.I := fun n => by
    rw [mul_smul, g1yb_tr_smul]
  have hQ : IsCompact (G1ybSh.val ⁻¹' (Icc (expProfile r + 2) M ×ℂ Icc 0 1)) := by
    have h0 : 0 < expProfile r + 2 := by
      have h1 := Real.add_one_le_exp r⁻¹
      have h2 := Real.exp_one_lt_three
      have h3 : 2 < r⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) hr]
        linarith
      unfold expProfile
      linarith
    rw [g1yb_isOpenEmbedding_val.isEmbedding.isCompact_iff, image_preimage_eq_of_subset]
    · exact isCompact_Icc.reProdIm isCompact_Icc
    · intro z hz
      exact ⟨⟨z, h0.trans_le hz.1.1⟩, rfl⟩
  have hmem : ∀ n, B n • t (n + n₀) ∈ G1ybSh.val ⁻¹' (Icc (expProfile r + 2) M ×ℂ Icc 0 1) := by
    intro n
    have hre : (B n • t (n + n₀)).1.re = (A (n + n₀) • t (n + n₀)).1.re := by
      rw [hB]; simp
    have him : (B n • t (n + n₀)).1.im = Int.fract (A (n + n₀) • t (n + n₀)).1.im := by
      rw [hB, ← Int.self_sub_floor, Complex.add_im, Complex.mul_I_im, Complex.intCast_re]
      push_cast
      ring
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hre]; exact hA (n + n₀)
    · exact (g1yb_re_le_max _ _).trans (hn₀ (n + n₀) (Nat.le_add_left _ _)).le
    · rw [him]; exact Int.fract_nonneg _
    · rw [him]; exact (Int.fract_lt_one _).le
  obtain ⟨σ, hσ, φ, hφ, hlim⟩ := hQ.tendsto_subseq hmem
  have ht2 : Tendsto (fun n => t (φ n + n₀)) atTop (𝓝 τ) :=
    ((tendsto_add_atTop_iff_nat n₀).2 htτ).comp hφ.tendsto_atTop
  obtain ⟨C, hC, -⟩ := g1yb_proper (A := fun n => B (φ n)) ht2 hlim fun _ => rfl
  exact ⟨C, by rw [hC]; exact hσ.1.1⟩

/-- **The shapes of the tori isomorphic to some `S_a`, `0 < |a| < r`, form an open set.** -/
theorem g1yb_node_isOpen {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 2) :
    IsOpen {τ : G1ybSh | ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < r ∧ ∃ A : SL2, A • τ = g1yb_sa a} := by
  have hset : {τ : G1ybSh | ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < r ∧ ∃ A : SL2, A • τ = g1yb_sa a} =
      ⋃ A : SL2, {τ : G1ybSh | expProfile r + 2 < (A • τ).1.re} :=
    Set.ext fun τ => (g1yb_node_iff' hr hr2 τ).trans (by simp only [mem_iUnion]; rfl)
  rw [hset]
  exact isOpen_iUnion fun A => isOpen_lt continuous_const
    (Complex.continuous_re.comp (g1yb_continuous_val.comp (continuous_const_smul A)))

/-! ## 6. Continuous multipliers -/

section Const

variable {X : Type*} [TopologicalSpace X] {V : Set X} {t t' : X → G1ybSh} {A : X → SL2}

lemma g1yb_int_mul_re (n : ℤ) (z : ℂ) : ((n : ℂ) * z).re = n * z.re := by simp

lemma g1yb_int_mul_im (n : ℤ) (z : ℂ) : ((n : ℂ) * z).im = n * z.im := by simp

/-- An integer-valued function which is continuous as a real function is locally constant. -/
lemma g1yb_int_const {n : X → ℤ} {x : X} (h : ContinuousWithinAt (fun y => (n y : ℝ)) V x) :
    ∀ᶠ y in 𝓝[V] x, n y = n x := by
  have := h.tendsto.eventually_mem (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [this] with y hy
  rw [Metric.mem_ball, Int.dist_cast_real] at hy
  by_contra hne
  have h1 := Int.one_le_abs (sub_ne_zero.2 hne)
  rw [Int.dist_eq'] at hy
  have h2 : (1 : ℝ) ≤ (|n y - n x| : ℤ) := by exact_mod_cast h1
  linarith

/-- **Continuous multipliers have locally constant matrices**: if `A_x τ_x = τ'_x` on `V` and
`τ_x`, `τ'_x`, `c(A_x, τ_x)` are continuous on `V`, then `A_x` is locally constant on `V`. -/
theorem g1yb_locally_const (ht : ContinuousOn t V) (ht' : ContinuousOn t' V)
    (hA : ∀ x ∈ V, A x • t x = t' x) (hc : ContinuousOn (fun x => g1yb_c (A x) (t x)) V)
    {x : X} (hx : x ∈ V) : ∀ᶠ y in 𝓝[V] x, A y = A x := by
  have t1 : ContinuousOn (fun x => (t x).1) V := g1yb_continuous_val.comp_continuousOn ht
  have t1' : ContinuousOn (fun x => (t' x).1) V := g1yb_continuous_val.comp_continuousOn ht'
  have re : ∀ {f : X → ℂ}, ContinuousOn f V → ContinuousOn (fun x => (f x).re) V :=
    fun h => Complex.continuous_re.comp_continuousOn h
  have im : ∀ {f : X → ℂ}, ContinuousOn f V → ContinuousOn (fun x => (f x).im) V :=
    fun h => Complex.continuous_im.comp_continuousOn h
  have k1 := fun y (hy : y ∈ V) => g1yb_c_tau (A y) (t y)
  have k2 := fun y (hy : y ∈ V) => g1yb_c_I (A y) (t y)
  have hne : ∀ y ∈ V, (t' y).1.re ≠ 0 := fun y _ => (t' y).2.ne'
  have q : ContinuousOn (fun y => (((A y).1 0 1 : ℤ) : ℝ)) V := by
    refine ((im hc).neg.div (re t1') hne).congr fun y hy => ?_
    have e := congrArg Complex.re (k2 y hy)
    rw [hA y hy, Complex.add_re, Complex.mul_I_re, Complex.mul_I_re, Complex.intCast_im, neg_zero,
      add_zero, g1yb_int_mul_re] at e
    change (((A y).1 0 1 : ℤ) : ℝ) = -(g1yb_c (A y) (t y)).im / (t' y).1.re
    rw [e, mul_div_cancel_right₀ _ (hne y hy)]
  have s : ContinuousOn (fun y => (((A y).1 1 1 : ℤ) : ℝ)) V := by
    refine ((re hc).sub (q.mul (im t1'))).congr fun y hy => ?_
    have e := congrArg Complex.im (k2 y hy)
    rw [hA y hy, Complex.add_im, Complex.mul_I_im, Complex.mul_I_im, Complex.intCast_re,
      g1yb_int_mul_im] at e
    change (((A y).1 1 1 : ℤ) : ℝ) =
      (g1yb_c (A y) (t y)).re - (((A y).1 0 1 : ℤ) : ℝ) * (t' y).1.im
    rw [e]
    ring
  have p : ContinuousOn (fun y => (((A y).1 0 0 : ℤ) : ℝ)) V := by
    refine ((re (hc.mul t1)).div (re t1') hne).congr fun y hy => ?_
    have e := congrArg Complex.re (k1 y hy)
    rw [hA y hy, Complex.add_re, Complex.mul_I_re, Complex.intCast_im, neg_zero,
      add_zero, g1yb_int_mul_re] at e
    change (((A y).1 0 0 : ℤ) : ℝ) = (g1yb_c (A y) (t y) * (t y).1).re / (t' y).1.re
    rw [e, mul_div_cancel_right₀ _ (hne y hy)]
  have r : ContinuousOn (fun y => (((A y).1 1 0 : ℤ) : ℝ)) V := by
    refine ((im (hc.mul t1)).sub (p.mul (im t1'))).congr fun y hy => ?_
    have e := congrArg Complex.im (k1 y hy)
    rw [hA y hy, Complex.add_im, Complex.mul_I_im, Complex.intCast_re,
      g1yb_int_mul_im] at e
    change (((A y).1 1 0 : ℤ) : ℝ) =
      (g1yb_c (A y) (t y) * (t y).1).im - (((A y).1 0 0 : ℤ) : ℝ) * (t' y).1.im
    rw [e]
    ring
  filter_upwards [g1yb_int_const (p x hx), g1yb_int_const (q x hx), g1yb_int_const (r x hx),
    g1yb_int_const (s x hx)] with y h1 h2 h3 h4
  exact g1yb_eq_of_entries h1 h2 h3 h4

/-- Conversely, a locally constant matrix has a continuous multiplier. -/
theorem g1yb_mult_continuousOn (ht : ContinuousOn t V)
    (h : ∀ x ∈ V, ∀ᶠ y in 𝓝[V] x, A y = A x) :
    ContinuousOn (fun x => g1yb_c (A x) (t x)) V := fun x hx => by
  refine (((g1yb_c_continuous (A x)).comp_continuousOn ht) x hx).congr_of_eventuallyEq ?_ rfl
  filter_upwards [h x hx] with y hy
  rw [hy]
  rfl

end Const

end GWMemoir
