import SFT.MarkedInvariance.UnionGermSheets
import SFT.Marked.FrameProduct
import Polyfold.Chapter4.ScFormsWedgeAssociativity

/-!
# Frames of sheets with a sign

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §9.3.

* `Sheet.IsFrame S y v s`: `v` is a frame of the tangent space of the sheet `S` at `y`, with the sign `s`. The length of `v` may have another name than the dimension of `S`.
* `Sheet.posFrames_eq_of_isFrame`: two sheets with a common frame of the same sign have the same positive frames.
* `Sheet.IsFrame.prod`, `Sheet.IsFrame.map`, `Sheet.IsFrame.cast`, `Sheet.IsFrame.signed`, `Sheet.isFrame_full`: the frames of the sheets which are made from others.
* **`Sheet.IsFrame.swap`**: the exchange of two blocks of lengths `p`, `q` in a frame multiplies the sign by `(-1)^{pq}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology MeasureTheory

namespace SFT

noncomputable section

/-- The permutation `π` of the coordinates. -/
def permP {m : ℕ} (π : Equiv.Perm (Fin m)) : Par m →L[ℝ] Par m := LinearMap.toContinuousLinearMap (Matrix.toLin (parBasis m) (parBasis m) (Matrix.transpose (π.permMatrix ℝ)))

theorem permP_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) : permP π (parBasis m i) = parBasis m (π i) := by
  change Matrix.toLin (parBasis m) (parBasis m) _ (parBasis m i) = _
  rw [Matrix.toLin_self, Finset.sum_eq_single (π i)]
  · simp [Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  · intro j _ hj
    simp [Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem det_permP {m : ℕ} (π : Equiv.Perm (Fin m)) : (permP π).det = ((Equiv.Perm.sign π : ℤ) : ℝ) := by
  change LinearMap.det (Matrix.toLin (parBasis m) (parBasis m) _) = _
  rw [LinearMap.det_toLin, Matrix.det_transpose, Matrix.det_permutation]

namespace Sheet

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {m m' l p q r : ℕ}

/-- **`v` is a frame of the tangent space of `S` at `y` with the sign `s`.** -/
def IsFrame (S : Sheet E m) (y : E) (v : Fin l → E) (s : ℝ) : Prop :=
  ∃ h : m = l, ∃ u ∈ S.dom, S.φ u = y ∧ ∃ L : Par m →L[ℝ] Par m, 0 < s * S.sgn u * L.det ∧ ∀ i, v (Fin.cast h i) = S.dφ u (L (parBasis m i))

theorem IsFrame.mem {S : Sheet E m} {y : E} {v : Fin l → E} {s : ℝ} (h : S.IsFrame y v s) : y ∈ S.carrier := by
  obtain ⟨-, u, hu, rfl, -⟩ := h; exact mem_image_of_mem _ hu

theorem isFrame_of_mem_posFrames {S : Sheet E m} {y : E} {v : Fin m → E} (h : v ∈ S.posFrames y) : S.IsFrame y v 1 := by
  obtain ⟨u, hu, hy, L, hL, rfl⟩ := h
  exact ⟨rfl, u, hu, hy, L, by rwa [one_mul], fun i => rfl⟩

theorem sum_dφ (S : Sheet E m) (u : Par m) (L : Par m →L[ℝ] Par m) (w : Par m) : ∑ j, w j • S.dφ u (L (parBasis m j)) = S.dφ u (L w) := by
  have k1 : w = ∑ i, w i • parBasis m i := by
    conv_lhs => rw [← (parBasis _).sum_repr w]
    rfl
  conv_rhs => rw [k1]
  simp only [map_sum, map_smul]

/-- **The positive frames are the images of one frame** of the sign `s` under the maps whose determinant has the sign `s`. -/
theorem IsFrame.posFrames_eq {S : Sheet E m} {y : E} {v : Fin m → E} {s : ℝ} (h : S.IsFrame y v s) : S.posFrames y = {w | ∃ M : Par m →L[ℝ] Par m, 0 < s * M.det ∧ w = fun i => ∑ j, M (parBasis m i) j • v j} := by
  obtain ⟨hm, u, hu, rfl, L, hL, hv⟩ := h
  obtain rfl : v = fun i => S.dφ u (L (parBasis m i)) := funext hv
  have hL0 : L.det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hL; exact lt_irrefl _ hL
  let B := L.toContinuousLinearEquivOfDetNeZero hL0
  have hB : ∀ w, L (B.symm w) = w := B.apply_symm_apply
  ext w
  constructor
  · rintro ⟨u', hu', huu, L', hL', rfl⟩
    obtain rfl := S.injOn_φ hu' hu huu
    let M : Par m →L[ℝ] Par m := (B.symm : Par m →L[ℝ] Par m).comp L'
    have hd : L.det * M.det = L'.det := by
      have h5 : (L : Par m →ₗ[ℝ] Par m) ∘ₗ (M : Par m →ₗ[ℝ] Par m) = (L' : Par m →ₗ[ℝ] Par m) := LinearMap.ext fun w => hB (L' w)
      exact (LinearMap.det_comp _ _).symm.trans (congrArg LinearMap.det h5)
    refine ⟨M, ?_, funext fun i => ?_⟩
    · have h6 := mul_pos hL hL'
      rw [← hd] at h6
      exact pos_of_sq_mul_pos (r := S.sgn u' * L.det) (by calc (0 : ℝ) < _ := h6
        _ = _ := by ring)
    · rw [S.sum_dφ]; exact congrArg _ (hB _).symm
  · rintro ⟨M, hM, rfl⟩
    refine ⟨u, hu, rfl, L.comp M, ?_, funext fun i => S.sum_dφ u L _⟩
    rw [show (L.comp M).det = L.det * M.det from LinearMap.det_comp _ _]
    have hs : s ≠ 0 := fun h0 => by rw [h0, zero_mul] at hM; exact lt_irrefl _ hM
    exact pos_of_sq_mul_pos (r := s) (by calc (0 : ℝ) < _ := mul_pos hL hM
      _ = _ := by ring)

/-- **Two sheets with a common frame of the same sign have the same oriented tangent space.** -/
theorem posFrames_eq_of_isFrame {S S₀ : Sheet E m} {y y₀ : E} {v : Fin l → E} {s : ℝ} (h : S.IsFrame y v s) (h₀ : S₀.IsFrame y₀ v s) : S.posFrames y = S₀.posFrames y₀ := by
  obtain rfl := h.choose
  rw [h.posFrames_eq, h₀.posFrames_eq]

theorem IsFrame.cast {S : Sheet E m} {y : E} {v : Fin l → E} {s : ℝ} (h : S.IsFrame y v s) (hm : m = m') : (S.cast hm).IsFrame y v s := by subst hm; exact h

theorem IsFrame.reindex {S : Sheet E m} {y : E} {v : Fin l → E} {s : ℝ} (h : S.IsFrame y v s) {l' : ℕ} (hl : l' = l) : S.IsFrame y (fun i => v (Fin.cast hl i)) s := by subst hl; exact h

theorem IsFrame.map {S : Sheet E m} {y : E} {v : Fin l → E} {s : ℝ} (h : S.IsFrame y v s) (e : E ≃L[ℝ] E') : (S.map e).IsFrame (e y) (fun i => e (v i)) s := by
  obtain ⟨hm, u, hu, rfl, L, hL, hv⟩ := h
  exact ⟨hm, u, hu, rfl, L, hL, fun i => congrArg e (hv i)⟩

theorem IsFrame.signed {S : Sheet E m} {y : E} {v : Fin l → E} {s : ℝ} (h : S.IsFrame y v s) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : (S.signed hε).IsFrame y v (ε * s) := by
  obtain ⟨hm, u, hu, rfl, L, hL, hv⟩ := h
  refine ⟨hm, u, hu, rfl, L, ?_, hv⟩
  change 0 < ε * s * (ε * S.sgn u) * L.det
  have h1 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  calc (0 : ℝ) < _ := hL
    _ = (ε * ε) * (s * S.sgn u * L.det) := by rw [h1, one_mul]
    _ = _ := by ring

theorem isFrame_full (t : Par r) : (full r).IsFrame t (parBasis r) 1 :=
  ⟨rfl, t, mem_univ _, rfl, ContinuousLinearMap.id ℝ _, by rw [show (ContinuousLinearMap.id ℝ (Par r)).det = 1 from LinearMap.det_id]; change (0 : ℝ) < 1 * 1 * 1; norm_num, fun i => rfl⟩

theorem IsFrame.prod {S : Sheet E p} {S' : Sheet E' q} {y : E} {y' : E'} {v : Fin p → E} {v' : Fin q → E'} {s s' : ℝ} (h : S.IsFrame y v s) (h' : S'.IsFrame y' v' s') : (S.prod S').IsFrame (y, y') (appendFrame v v') (s * s') := by
  obtain ⟨hm, u, hu, rfl, L, hL, hv⟩ := h
  obtain ⟨hm', u', hu', rfl, L', hL', hv'⟩ := h'
  have hxd : joinP p q (u, u') ∈ (S.prod S').dom := ⟨by change fstP p q _ ∈ _; rwa [fstP_joinP], by change sndP p q _ ∈ _; rwa [sndP_joinP]⟩
  refine ⟨rfl, joinP p q (u, u'), hxd, Prod.ext (congrArg S.φ (fstP_joinP _ _)) (congrArg S'.φ (sndP_joinP _ _)), blockP L L', ?_, fun i => ?_⟩
  · rw [det_blockP]
    change 0 < s * s' * (S.sgn (fstP p q _) * S'.sgn (sndP p q _)) * _
    rw [fstP_joinP, sndP_joinP]
    calc (0 : ℝ) < _ := mul_pos hL hL'
      _ = _ := by ring
  · rw [dφ_prod_join]
    change _ = (S.dφ u (fstP p q (joinP p q (L (fstP p q _), L' (sndP p q _)))), S'.dφ u' (sndP p q (joinP p q (L (fstP p q _), L' (sndP p q _)))))
    rw [fstP_joinP, sndP_joinP]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have h1 : fstP p q (parBasis (p + q) (Fin.castAdd q i)) = parBasis p i := by
        ext j; simp [parBasis, fstP_apply, PiLp.single_apply, Fin.castAdd_inj]
      have h2 : sndP p q (parBasis (p + q) (Fin.castAdd q i)) = 0 := by
        ext j; simp [parBasis, sndP_apply, PiLp.single_apply]
        intro h3; exact absurd (congrArg Fin.val h3) (by simp; omega)
      rw [h1, h2, map_zero, map_zero, ← hv i]
      exact Fin.append_left _ _ i
    · have h1 : sndP p q (parBasis (p + q) (Fin.natAdd p i)) = parBasis q i := by
        ext j; simp [parBasis, sndP_apply, PiLp.single_apply]
      have h2 : fstP p q (parBasis (p + q) (Fin.natAdd p i)) = 0 := by
        ext j; simp [parBasis, fstP_apply, PiLp.single_apply]
        intro h3; exact absurd (congrArg Fin.val h3) (by simp; omega)
      rw [h1, h2, map_zero, map_zero, ← hv' i]
      exact Fin.append_right _ _ i

/-- A permutation of the vectors of a frame multiplies the sign by the sign of the permutation. -/
theorem IsFrame.perm {S : Sheet E m} {y : E} {v : Fin l → E} {s : ℝ} (h : S.IsFrame y v s) (π : Equiv.Perm (Fin l)) : S.IsFrame y (v ∘ π) (((Equiv.Perm.sign π : ℤ) : ℝ) * s) := by
  obtain ⟨rfl, u, hu, rfl, L, hL, hv⟩ := h
  refine ⟨rfl, u, hu, rfl, L.comp (permP π), ?_, fun i => ?_⟩
  · rw [show (L.comp (permP π)).det = L.det * (permP π).det from LinearMap.det_comp _ _, det_permP]
    have h1 : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> norm_num
    calc (0 : ℝ) < _ := hL
      _ = (((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ)) * (s * S.sgn u * L.det) := by rw [h1, one_mul]
      _ = _ := by ring
  · change v (π i) = S.dφ u (L (permP π (parBasis m i)))
    rw [permP_apply]
    exact hv (π i)

/-- **The exchange of two blocks** of a frame. -/
theorem IsFrame.swap {S : Sheet E m} {y : E} {a : Fin l → E} {b : Fin p → E} {c : Fin q → E} {s : ℝ} (h : S.IsFrame y (Fin.append a (Fin.append b c)) s) :
    S.IsFrame y (Fin.append a (Fin.append c b)) ((-1 : ℝ) ^ (p * q) * s) := by
  let ρ : Equiv.Perm (Fin (p + q)) := finRotate (p + q) ^ p
  let π : Equiv.Perm (Fin (l + (p + q))) := finSumFinEquiv.permCongr (Equiv.Perm.sumCongr 1 ρ)
  have hπ : ((Equiv.Perm.sign π : ℤ) : ℝ) = (-1) ^ (p * q) := by
    rw [show Equiv.Perm.sign π = Equiv.Perm.sign ρ by
      rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, one_mul]]
    exact Polyfold.sign_finRotate_pow p q
  have h1 := (h.perm π).reindex (l' := l + (q + p)) (by omega)
  rw [hπ] at h1
  have hρ : ∀ i : Fin (p + q), (ρ i).val = (i.val + p) % (p + q) := fun i => Polyfold.wedge_val_finRotate_pow p i
  convert h1 using 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have h2 : π (Fin.cast (by omega) (Fin.castAdd (q + p) i)) = Fin.castAdd (p + q) i := by
      have h3 : (Fin.cast (by omega) (Fin.castAdd (q + p) i) : Fin (l + (p + q))) = finSumFinEquiv (Sum.inl i) := Fin.ext rfl
      rw [h3]; simp [π, Equiv.permCongr_apply]
    rw [Function.comp_apply, h2, Fin.append_left, Fin.append_left]
  · have h2 : π (Fin.cast (by omega) (Fin.natAdd l i)) = Fin.natAdd l (ρ (Fin.cast (by omega) i)) := by
      have h3 : (Fin.cast (by omega) (Fin.natAdd l i) : Fin (l + (p + q))) = finSumFinEquiv (Sum.inr (Fin.cast (by omega) i)) := Fin.ext rfl
      rw [h3]; simp [π, Equiv.permCongr_apply]
    rw [Function.comp_apply, h2, Fin.append_right, Fin.append_right]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have h4 : ρ (Fin.cast (by omega) (Fin.castAdd p j)) = Fin.natAdd p j := Fin.ext (by
        rw [hρ]; change (j.val + p) % (p + q) = p + j.val; rw [Nat.mod_eq_of_lt (by have := j.2; omega), add_comm])
      rw [h4, Fin.append_left, Fin.append_right]
    · have h4 : ρ (Fin.cast (by omega) (Fin.natAdd q j)) = Fin.castAdd q j := Fin.ext (by
        rw [hρ]; change (q + j.val + p) % (p + q) = j.val; rw [show q + j.val + p = j.val + (p + q) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := j.2; omega)])
      rw [h4, Fin.append_right, Fin.append_left]

end Sheet

end

end SFT
