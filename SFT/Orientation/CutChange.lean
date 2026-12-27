import SFT.Orientation.ComplexPart

/-!
# Independence of the cut-off functions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15 (the exchange of the ends of two operators does not depend on the cut-off functions).

The exchange at a puncture is a rotation `R_z` with an angle which is a function on the surface, `z = c + iχ`. If `z₀` and `z₁` are two such functions with `c, χ ≥ 0`, then `z_m = (z₀ + z₁) / |z₀ + z₁|` is one, and `z_m² = z₀ z₁`.
So `R_{z₁} = R_{z_m} R_{z₀}⁻¹ R_{z_m}`. The three rotations act on orientations as maps between sets with two elements, and it follows that `R_{z₀}` and `R_{z₁}` act in the same way. No path of cut-off functions is needed.

* `glue_eq_of_mid`: the statement on orientations.
* `EndCut.mid`: the function `z_m`.
* `EndMaps.secs_comp`, `EndMaps.forms_comp`: the rotations for `z` and `z'` compose to the rotation for `z z'`.
* **`glue_eq_of_cuts`**: two exchanges at a puncture with different cut-off functions act in the same way on orientations.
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

/-! ## 1. Orientations -/

section Abstract

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {T : FredholmOp E F} {S : FredholmOp G H} {A₀ A₁ Aₘ : E ≃L[ℝ] G} {Γ₀ Γ₁ Γₘ : F ≃L[ℝ] H}

theorem Near.symm (h : Near A₀ Γ₀ T S) : Near A₀.symm Γ₀.symm S T := by
  have h1 : ∀ v, T.1 (A₀.symm v) = Γ₀.symm ((conjOp A₀ Γ₀ T).1 v) := fun v => by
    obtain ⟨w, rfl⟩ := A₀.surjective v
    rw [conjOp_spec, A₀.symm_apply_apply, Γ₀.symm_apply_apply]
  exact (Cpt.conj A₀.symm Γ₀.symm h1 (conjOp_spec A₀.symm Γ₀.symm S) h).symm

theorem glue_symm_glue (h : Near A₀ Γ₀ T S) (r : Or T) : glue h.symm (glue h r) = r := by
  rw [glue_glue h h.symm (h.trans h.symm), glue_congr (h.trans h.symm) (near_refl (Cpt.refl T)) (fun v => A₀.symm_apply_apply v) (fun v => Γ₀.symm_apply_apply v), glue_refl]

/-- **If `A₁ = Aₘ A₀⁻¹ Aₘ`, then `A₀` and `A₁` act in the same way on orientations.** -/
theorem glue_eq_of_mid (h₀ : Near A₀ Γ₀ T S) (h₁ : Near A₁ Γ₁ T S) (hm : Near Aₘ Γₘ T S) (hA : ∀ v, A₁ v = Aₘ (A₀.symm (Aₘ v))) (hΓ : ∀ v, Γ₁ v = Γₘ (Γ₀.symm (Γₘ v))) (r : Or T) : glue h₀ r = glue h₁ r := by
  have e : glue h₁ r = glue hm (glue h₀.symm (glue hm r)) := by
    rw [glue_glue hm h₀.symm (hm.trans h₀.symm), glue_glue (hm.trans h₀.symm) hm ((hm.trans h₀.symm).trans hm)]
    exact glue_congr _ _ hA hΓ r
  have key : ∀ r, glue hm r = glue h₀ r ∨ ∀ r, glue hm r = sgn 1 (glue h₀ r) := fun r => by
    rcases eq_or_eq_sgn (glue h₀ r) (glue hm r) with h | h
    · exact Or.inl h
    · refine Or.inr fun q => ?_
      rcases eq_or_eq_sgn r q with rfl | rfl
      · exact h
      · rw [glue_sgn, glue_sgn, h]
  rcases key r with h | h
  · rw [e, h, glue_symm_glue, h]
  · rw [e, h, h r, glue_sgn, glue_symm_glue, glue_sgn, sgn_sgn]
    exact (sgn_of_even (by decide) _).symm

end Abstract

/-! ## 2. The cut-off functions -/

open EndSystem EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Φ : B.Frame V A}

/-- The angle of the rotation is between `0` and `π/2`. -/
def AnglePos (C : Φ.EndCut) : Prop := ∀ y, 0 ≤ C.c y ∧ 0 ≤ C.χ.χ y

theorem AnglePos.at_x {C : Φ.EndCut} (h : AnglePos C) : C.χ.χ Φ.x = 1 := by
  have h1 := C.sq Φ.x
  rw [C.at_x] at h1
  nlinarith [(h Φ.x).2]

section Mid

variable (C C' : Φ.EndCut)

/-- `|z + z'|`. -/
def midN (y : X.S) : ℝ := Real.sqrt (2 + 2 * (C.c y * C'.c y + C.χ.χ y * C'.χ.χ y))

variable {C C'}

lemma midN_pos (h : AnglePos C) (h' : AnglePos C') (y : X.S) : 0 < 2 + 2 * (C.c y * C'.c y + C.χ.χ y * C'.χ.χ y) := by
  have h1 := mul_nonneg (h y).1 (h' y).1
  have h2 := mul_nonneg (h y).2 (h' y).2
  linarith

lemma midN_sq (h : AnglePos C) (h' : AnglePos C') (y : X.S) : midN C C' y * midN C C' y = 2 + 2 * (C.c y * C'.c y + C.χ.χ y * C'.χ.χ y) := Real.mul_self_sqrt (midN_pos h h' y).le

lemma midN_ne (h : AnglePos C) (h' : AnglePos C') (y : X.S) : midN C C' y ≠ 0 := (Real.sqrt_pos.2 (midN_pos h h' y)).ne'

lemma smooth_midN (h : AnglePos C) (h' : AnglePos C') : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (midN C C') := fun y => by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun y => 2 + 2 * (C.c y * C'.c y + C.χ.χ y * C'.χ.χ y)) y :=
    contMDiffAt_const.add (contMDiffAt_const.mul (((C.smooth_c y).mul (C'.smooth_c y)).add ((C.χ.smooth y).mul (C'.χ.smooth y))))
  exact (Real.contDiffAt_sqrt (midN_pos h h' y).ne').contMDiffAt.comp y h1

lemma smooth_div (h : AnglePos C) (h' : AnglePos C') {f : X.S → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun y => (midN C C' y)⁻¹ * f y := fun y =>
  ((contDiffAt_inv ℝ (midN_ne h h' y)).contMDiffAt.comp y (smooth_midN h h' y)).mul (hf y)

/-- **The function `(z + z') / |z + z'|`.** -/
def mid (h : AnglePos C) (h' : AnglePos C') : Φ.EndCut where
  χ := ⟨fun y => (midN C C' y)⁻¹ * (C.χ.χ y + C'.χ.χ y), smooth_div h h' (C.χ.smooth.add C'.χ.smooth), by
      have h1 : tsupport (fun y => (midN C C' y)⁻¹ * (C.χ.χ y + C'.χ.χ y)) ⊆ tsupport C.χ.χ ∪ tsupport C'.χ.χ := by
        refine closure_minimal (fun y hy => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
        by_contra hn
        rw [mem_union, not_or] at hn
        exact hy (by change _ * _ = (0 : ℝ); rw [C.chi_zero hn.1, C'.chi_zero hn.2, add_zero, mul_zero])
      exact h1.trans (union_subset C.χ.supp C'.χ.supp), fun x hx => by
      filter_upwards [C.χ.near x hx, C'.χ.near x hx, C.near_c x hx, C'.near_c x hx] with y h1 h2 h3 h4
      simp only [midN, h1, h2, h3, h4]⟩
  c y := (midN C C' y)⁻¹ * (C.c y + C'.c y)
  smooth_c := smooth_div h h' (C.smooth_c.add C'.smooth_c)
  near_c x hx := by
    filter_upwards [C.χ.near x hx, C'.χ.near x hx, C.near_c x hx, C'.near_c x hx] with y h1 h2 h3 h4
    simp only [midN, h1, h2, h3, h4]
  sq y := by
    have h1 := midN_sq h h' y
    have h2 := midN_ne h h' y
    have h3 : (C.c y + C'.c y) * (C.c y + C'.c y) + (C.χ.χ y + C'.χ.χ y) * (C.χ.χ y + C'.χ.χ y) = midN C C' y * midN C C' y := by rw [h1]; linear_combination C.sq y + C'.sq y
    field_simp
    linear_combination h3
  off y hy := by
    have h0 : (midN C C' y)⁻¹ * (C.χ.χ y + C'.χ.χ y) = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => (midN C C' y)⁻¹ * (C.χ.χ y + C'.χ.χ y)) hy
    have h1 := (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (midN_ne h h' y))
    have h2 : C.χ.χ y = 0 := by linarith [(h y).2, (h' y).2]
    have h3 : C'.χ.χ y = 0 := by linarith [(h y).2, (h' y).2]
    have h4 : C.c y = 1 := by have := C.sq y; rw [h2] at this; nlinarith [(h y).1]
    have h5 : C'.c y = 1 := by have := C'.sq y; rw [h3] at this; nlinarith [(h' y).1]
    rw [h4, h5, midN, h2, h3, h4, h5]
    rw [show (2 + 2 * (1 * 1 + 0 * 0) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  at_x := by rw [C.at_x, C'.at_x, add_zero, mul_zero]
  ge p hp := by
    have h1 : X.polar Φ.φ p ∈ tsupport C.χ.χ ∪ tsupport C'.χ.χ := by
      refine closure_minimal (fun y hy => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _)) hp.2
      by_contra hn
      rw [mem_union, not_or] at hn
      exact hy (by change _ * _ = (0 : ℝ); rw [C.chi_zero hn.1, C'.chi_zero hn.2, add_zero, mul_zero])
    exact h1.elim (fun h2 => C.ge p ⟨hp.1, h2⟩) fun h2 => C'.ge p ⟨hp.1, h2⟩

/-- `z_m² = z z'`, the real part. -/
lemma mid_re (h : AnglePos C) (h' : AnglePos C') (y : X.S) : (mid h h').c y * (mid h h').c y - (mid h h').χ.χ y * (mid h h').χ.χ y = C'.c y * C.c y - C'.χ.χ y * C.χ.χ y := by
  have h1 := midN_sq h h' y
  have h2 := midN_ne h h' y
  have h3 := C.sq y
  have h4 := C'.sq y
  change (midN C C' y)⁻¹ * (C.c y + C'.c y) * ((midN C C' y)⁻¹ * (C.c y + C'.c y)) - (midN C C' y)⁻¹ * (C.χ.χ y + C'.χ.χ y) * ((midN C C' y)⁻¹ * (C.χ.χ y + C'.χ.χ y)) = _
  field_simp
  rw [_root_.sq (midN C C' y), h1]
  linear_combination (1 - 2 * C'.c y ^ 2) * h3 + (2 * C.χ.χ y ^ 2 - 1) * h4

/-- `z_m² = z z'`, the imaginary part. -/
lemma mid_im (h : AnglePos C) (h' : AnglePos C') (y : X.S) : (mid h h').c y * (mid h h').χ.χ y + (mid h h').χ.χ y * (mid h h').c y = C'.c y * C.χ.χ y + C'.χ.χ y * C.c y := by
  have h1 := midN_sq h h' y
  have h2 := midN_ne h h' y
  have h3 := C.sq y
  have h4 := C'.sq y
  change (midN C C' y)⁻¹ * (C.c y + C'.c y) * ((midN C C' y)⁻¹ * (C.χ.χ y + C'.χ.χ y)) + (midN C C' y)⁻¹ * (C.χ.χ y + C'.χ.χ y) * ((midN C C' y)⁻¹ * (C.c y + C'.c y)) = _
  field_simp
  rw [_root_.sq (midN C C' y), h1]
  linear_combination (-2 * C'.c y * C'.χ.χ y) * h3 + (-2 * C.c y * C.χ.χ y) * h4

end Mid

/-! ## 3. The composition of the rotations -/

section Comp

variable {C C' C₁ C₁' : Φ.EndCut} (M : Φ.EndMaps C hB hℓ m) (M' : Φ.EndMaps C' hB hℓ m) (M₁ : Φ.EndMaps C₁ hB hℓ m) (M₁' : Φ.EndMaps C₁' hB hℓ m)

theorem secs_fst (h) (u) {y : X.S} (hy : y ∉ W.pts) : sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (M.spliceS.equiv (M'.spliceS.equiv (h, u))).1 =
    (C.c y * C'.c y - C.χ.χ y * C'.χ.χ y) • sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h - (C.c y * C'.χ.χ y + C.χ.χ y * C'.c y) • Φ.Λ y (Mdl.pval (show 2 ≤ ℓ + m + 1 by omega) u (Φ.φ y)) := by
  change sev hB _ m y (M.cS (M'.cS h - M'.eS u) - M.eS (M'.rS h + M'.kS u)) = _
  rw [map_sub, map_add, map_sub, map_add, map_sub, M.cS_apply, M.cS_apply, M'.cS_apply, M'.eS_apply, M.eS_apply, M.eS_apply]
  by_cases hs : y ∈ Φ.U
  · obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl hs hy
    simp only [Frame.push]
    rw [← hp, Mdl.pval_expPolar, Mdl.pval_expPolar, Mdl.pval_expPolar, M'.rS_apply, M'.kS_apply, Φ.rd_mem hpU, hpy, C'.cc_mem hpU, hpy, map_smul, map_smul, Φ.proj y hs hy, sev_proj]
    module
  · have h1 : ∀ C : Φ.EndCut, y ∉ tsupport C.χ.χ := fun C h => hs (C.χ.supp h)
    simp only [Frame.push, C.chi_zero (h1 C), C'.chi_zero (h1 C')]
    module

open Classical in
theorem secs_snd (h) (u) (p : ℝ × ℝ) : Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (M.spliceS.equiv (M'.spliceS.equiv (h, u))).2 p =
    Frame.rd Φ.φ (fun y => (C.c y * C'.χ.χ y + C.χ.χ y * C'.c y) • Φ.Λ' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h)) p + (if p ∈ EndBundle.cyl X Φ.φ Φ.U then (C.c (X.polar Φ.φ p) * C'.c (X.polar Φ.φ p) - C.χ.χ (X.polar Φ.φ p) * C'.χ.χ (X.polar Φ.φ p)) else 1) • Mdl.val (show 2 ≤ ℓ + m + 1 by omega) u p := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  have e : ∀ a b : Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le, Mdl.val hk (a + b) p = Mdl.val hk a p + Mdl.val hk b p := fun a b => map_add (Mdl.valL hk p) a b
  have e' : ∀ a b : Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le, Mdl.val hk (a - b) p = Mdl.val hk a p - Mdl.val hk b p := fun a b => map_sub (Mdl.valL hk p) a b
  change Mdl.val hk (M.rS (M'.cS h - M'.eS u) + M.kS (M'.rS h + M'.kS u)) p = _
  rw [map_sub, map_add, e, e, e', M.rS_apply, M.rS_apply, M.kS_apply, M.kS_apply, M'.rS_apply, M'.kS_apply]
  by_cases hp : p ∈ EndBundle.cyl X Φ.φ Φ.U
  · rw [if_pos hp, Φ.rd_mem hp, Φ.rd_mem hp, Φ.rd_mem hp, Φ.rd_mem hp, M'.cS_apply, M'.eS_apply, Frame.push, Φ.val_polar hk u hp, map_smul, map_smul, Φ.inv _ hp.2 (Φ.polar_notMem hp), C.cc_mem hp, C'.cc_mem hp]
    module
  · have z : ∀ (C : Φ.EndCut) (q : X.S → V), Frame.rd Φ.φ (fun y => C.χ.χ y • q y) p = 0 := fun C q => Φ.rd_notMem (C := Φ.U) (fun y hy => by rw [C.chi_zero fun h => hy (C.χ.supp h), zero_smul]) hp
    have z' : Frame.rd Φ.φ (fun y => (C.c y * C'.χ.χ y + C.χ.χ y * C'.c y) • Φ.Λ' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h)) p = 0 :=
      Φ.rd_notMem (C := Φ.U) (fun y hy => by rw [C.chi_zero fun h => hy (C.χ.supp h), C'.chi_zero fun h => hy (C'.χ.supp h), mul_zero, zero_mul, add_zero, zero_smul]) hp
    rw [z, z, z, z', if_neg hp, C.cc_notMem fun h => hp ⟨h.1, C.χ.supp h.2⟩, C'.cc_notMem fun h => hp ⟨h.1, C'.χ.supp h.2⟩]
    module

/-- **The rotations compose as the functions `z`**, on the sections. -/
theorem secs_comp (hr : ∀ y, C.c y * C'.c y - C.χ.χ y * C'.χ.χ y = C₁.c y * C₁'.c y - C₁.χ.χ y * C₁'.χ.χ y) (hi : ∀ y, C.c y * C'.χ.χ y + C.χ.χ y * C'.c y = C₁.c y * C₁'.χ.χ y + C₁.χ.χ y * C₁'.c y) (v) :
    M.spliceS.equiv (M'.spliceS.equiv v) = M₁.spliceS.equiv (M₁'.spliceS.equiv v) := by
  obtain ⟨h, u⟩ := v
  refine Prod.ext (BunMap.sev_ext fun y hy => ?_) (Mdl.val_injective (show 2 ≤ ℓ + m + 1 by omega) fun p => ?_)
  · rw [secs_fst M M' h u hy, secs_fst M₁ M₁' h u hy, hr, hi]
  · rw [secs_snd, secs_snd]; simp only [hr, hi]

theorem forms_fst (h) (u) {y : X.S} (hy : y ∉ W.pts) (hs : y ∈ Φ.U) : B.ev hℓ m y (M.spliceF.equiv (M'.spliceF.equiv (h, u))).1 (X.ds Φ.φ y) =
    (C.c y * C'.c y - C.χ.χ y * C'.χ.χ y) • B.ev hℓ m y h (X.ds Φ.φ y) - ((1 / 2 : ℝ) * (C.c y * C'.χ.χ y + C.χ.χ y * C'.c y)) • Φ.Λ y (Mdl.pval (show 2 ≤ ℓ + m by omega) u (Φ.φ y)) := by
  have hk : 2 ≤ ℓ + m := by omega
  change B.ev hℓ m y (M.cF (M'.cF h - M'.eF u) - M.eF (M'.rF h + M'.kF u)) _ = _
  rw [map_sub, map_add, map_sub, map_add, map_sub, M.cF_apply, M.cF_apply, M'.cF_apply, M'.eF_apply, M.eF_apply, M.eF_apply]
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, Φ.pushF_ds C.χ hk _ hs hy, Φ.pushF_ds C'.χ hk _ hs hy]
  obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl hs hy
  simp only [Frame.push]
  rw [← hp, Mdl.pval_expPolar, Mdl.pval_expPolar, Mdl.pval_expPolar, M'.rF_apply, M'.kF_apply, Φ.rd_mem hpU, hpy, C'.cc_mem hpU, hpy, map_smul, map_smul, Φ.proj y hs hy, BunMap.ev_P h hy]
  module

theorem forms_off (h) (u) {y : X.S} (hs : y ∉ Φ.U) : B.ev hℓ m y (M.spliceF.equiv (M'.spliceF.equiv (h, u))).1 = B.ev hℓ m y h := by
  have hk : 2 ≤ ℓ + m := by omega
  have h1 : ∀ C : Φ.EndCut, y ∉ tsupport C.χ.χ := fun C h => hs (C.χ.supp h)
  change B.ev hℓ m y (M.cF (M'.cF h - M'.eF u) - M.eF (M'.rF h + M'.kF u)) = _
  rw [map_sub, map_add, map_sub, map_add, map_sub, M.cF_apply, M.cF_apply, M'.cF_apply, M'.eF_apply, M.eF_apply, M.eF_apply, Φ.pushF_off C.χ hk _ (h1 C), Φ.pushF_off C.χ hk _ (h1 C), Φ.pushF_off C'.χ hk _ (h1 C'), C.off y (h1 C), C'.off y (h1 C')]
  simp

open Classical in
theorem forms_snd (h) (u) (p : ℝ × ℝ) : Mdl.val (show 2 ≤ ℓ + m by omega) (M.spliceF.equiv (M'.spliceF.equiv (h, u))).2 p =
    Frame.rd Φ.φ (fun y => (2 * (C.c y * C'.χ.χ y + C.χ.χ y * C'.c y)) • Φ.Λ' y (B.ev hℓ m y h (X.ds Φ.φ y))) p + (if p ∈ EndBundle.cyl X Φ.φ Φ.U then (C.c (X.polar Φ.φ p) * C'.c (X.polar Φ.φ p) - C.χ.χ (X.polar Φ.φ p) * C'.χ.χ (X.polar Φ.φ p)) else 1) • Mdl.val (show 2 ≤ ℓ + m by omega) u p := by
  have hk : 2 ≤ ℓ + m := by omega
  have e : ∀ a b : Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le, Mdl.val hk (a + b) p = Mdl.val hk a p + Mdl.val hk b p := fun a b => map_add (Mdl.valL hk p) a b
  have e' : ∀ a b : Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le, Mdl.val hk (a - b) p = Mdl.val hk a p - Mdl.val hk b p := fun a b => map_sub (Mdl.valL hk p) a b
  change Mdl.val hk (M.rF (M'.cF h - M'.eF u) + M.kF (M'.rF h + M'.kF u)) p = _
  rw [map_sub, map_add, e, e, e', M.rF_apply, M.rF_apply, M.kF_apply, M.kF_apply, M'.rF_apply, M'.kF_apply]
  by_cases hp : p ∈ EndBundle.cyl X Φ.φ Φ.U
  · rw [if_pos hp, Φ.rd_mem hp, Φ.rd_mem hp, Φ.rd_mem hp, Φ.rd_mem hp, M'.cF_apply, M'.eF_apply, _root_.smul_apply, _root_.smul_apply, Φ.pushF_ds C'.χ hk _ hp.2 (Φ.polar_notMem hp), Frame.push, Φ.val_polar hk u hp, map_smul, map_smul, map_smul,
      Φ.inv _ hp.2 (Φ.polar_notMem hp), C.cc_mem hp, C'.cc_mem hp]
    module
  · have z : ∀ (C : Φ.EndCut) (q : X.S → V), Frame.rd Φ.φ (fun y => (2 * C.χ.χ y) • q y) p = 0 := fun C q => Φ.rd_notMem (C := Φ.U) (fun y hy => by rw [C.chi_zero fun h => hy (C.χ.supp h), mul_zero, zero_smul]) hp
    have z' : Frame.rd Φ.φ (fun y => (2 * (C.c y * C'.χ.χ y + C.χ.χ y * C'.c y)) • Φ.Λ' y (B.ev hℓ m y h (X.ds Φ.φ y))) p = 0 :=
      Φ.rd_notMem (C := Φ.U) (fun y hy => by rw [C.chi_zero fun h => hy (C.χ.supp h), C'.chi_zero fun h => hy (C'.χ.supp h), mul_zero, zero_mul, add_zero, mul_zero, zero_smul]) hp
    rw [z, z, z, z', if_neg hp, C.cc_notMem fun h => hp ⟨h.1, C.χ.supp h.2⟩, C'.cc_notMem fun h => hp ⟨h.1, C'.χ.supp h.2⟩]
    module

/-- **The rotations compose as the functions `z`**, on the forms. -/
theorem forms_comp (hr : ∀ y, C.c y * C'.c y - C.χ.χ y * C'.χ.χ y = C₁.c y * C₁'.c y - C₁.χ.χ y * C₁'.χ.χ y) (hi : ∀ y, C.c y * C'.χ.χ y + C.χ.χ y * C'.c y = C₁.c y * C₁'.χ.χ y + C₁.χ.χ y * C₁'.c y) (v) :
    M.spliceF.equiv (M'.spliceF.equiv v) = M₁.spliceF.equiv (M₁'.spliceF.equiv v) := by
  obtain ⟨h, u⟩ := v
  refine Prod.ext (B.ev_inj fun y => ?_) (Mdl.val_injective (show 2 ≤ ℓ + m by omega) fun p => ?_)
  · by_cases hy : y ∈ W.pts
    · exact (ev_of_pt hy).trans (ev_of_pt hy).symm
    by_cases hs : y ∈ Φ.U
    · refine Φ.form_ext (B.ev_mem_forms _).1 (B.ev_mem_forms _).1 hs hy ?_
      rw [forms_fst M M' h u hy hs, forms_fst M₁ M₁' h u hy hs, hr, hi]
    · rw [forms_off M M' h u hs, forms_off M₁ M₁' h u hs]
  · rw [forms_snd, forms_snd]; simp only [hr, hi]

end Comp

/-! ## 4. Two exchanges at a puncture -/

/-- **Two exchanges with different cut-off functions act in the same way on orientations**, if the exchange with every cut-off function takes `T` to `S`. -/
theorem glue_eq_of_cuts (hΓ : Φ.x ∈ W.Γ) (hU : Φ.x ∈ Φ.U) {C C' : Φ.EndCut} (h : AnglePos C) (h' : AnglePos C') (M : Φ.EndMaps C hB hℓ m) (M' : Φ.EndMaps C' hB hℓ m)
    {T : FredholmOp ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le) ((B.sp ℓ hℓ) m × Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le)}
    {S : FredholmOp ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le) ((B.sp ℓ hℓ) m × Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le)}
    (hn : ∀ (C : Φ.EndCut) (M : Φ.EndMaps C hB hℓ m), Near M.spliceS.equiv M.spliceF.equiv T S) (r : Or T) : glue (hn C M) r = glue (hn C' M') r := by
  obtain ⟨N⟩ := Φ.nonempty_endMaps (mid h h') hB hℓ m hΓ hU
  refine glue_eq_of_mid (hn C M) (hn C' M') (hn _ N) (fun v => ?_) (fun v => ?_) r
  · have h1 := secs_comp N M M N (fun y => by ring) (fun y => by ring) (M.spliceS.equiv.symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [h1, ContinuousLinearEquiv.symm_apply_apply, secs_comp N N M' M (mid_re h h') (mid_im h h'), ContinuousLinearEquiv.apply_symm_apply]
  · have h1 := forms_comp N M M N (fun y => by ring) (fun y => by ring) (M.spliceF.equiv.symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [h1, ContinuousLinearEquiv.symm_apply_apply, forms_comp N N M' M (mid_re h h') (mid_im h h'), ContinuousLinearEquiv.apply_symm_apply]

end SFT.Orientation
