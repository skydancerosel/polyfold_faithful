import SFT.Building.ClassicalPatching
import SFT.Building.FilledCoreLocal
import SFT.Building.FormTransport

/-!
# The Cauchy–Riemann operator depends continuously on the complex structure of the surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

`κ_p` is a smooth finite-dimensional family of complex structures on a surface, equal to `j` on a neighbourhood `N` of the punctures and nodal points, with `χ_p = ½ (1 - j κ_p)` injective.

* `shiftInv_vec`: `χ⁻¹` and `κ χ⁻¹` in a holomorphic coordinate for `j`.
* **`continuous_shiftedOp`**: the operators `h ↦ ½ (P ∇h χ_p⁻¹ + K ∇h κ_p χ_p⁻¹) + A h`, on fixed spaces of sections and forms, depend continuously on `p` for the operator norm.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT.Orientation

open EndSystem NodedSurface EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {ℓ m : ℕ}

/-- `χ⁻¹` in the coordinate `φ`. -/
def rd1 (φ : OpenPartialHomeomorph X.S ℂ) (κ : AlmostComplexStructure E2 X.S) (y : X.S) : ℂ →L[ℝ] ℂ := (X.dφ φ y).comp ((shiftInv X.j κ y).comp (X.vec φ y))

/-- `χ⁻¹` and `κ χ⁻¹` on the vector with the coordinate `e`. -/
theorem shiftInv_vec {φ : OpenPartialHomeomorph X.S ℂ} {c : X.S} (hφ : X.IsHolChart φ c) {y : X.S} (hy : y ∈ φ.source) {κ : AlmostComplexStructure E2 X.S} (hi : Injective (shiftJ X.j κ y)) (e : ℂ) :
    shiftInv X.j κ y (X.vec φ y e) = X.vec φ y (rd1 φ κ y e) ∧ κ.J y (shiftInv X.j κ y (X.vec φ y e)) = X.vec φ y (2 * (Complex.I * e) - Complex.I * rd1 φ κ y e) := by
  have h1 : shiftInv X.j κ y (X.vec φ y e) = X.vec φ y (rd1 φ κ y e) := (hφ.vec_dφ hy _).symm
  refine ⟨h1, ?_⟩
  set w := shiftInv X.j κ y (X.vec φ y e) with hw
  have h2 : (1 / 2 : ℝ) • (w - X.j.J y (κ.J y w)) = X.vec φ y e := DFunLike.congr_fun (shiftJ_comp_shiftInv hi) (X.vec φ y e)
  have h3 : X.j.J y (X.j.J y (κ.J y w)) = -κ.J y w := DFunLike.congr_fun (X.j.sq y) _
  have h4 : X.j.J y (κ.J y w) = w - (2 : ℝ) • X.vec φ y e := by rw [← h2, smul_smul]; norm_num
  have h5 : κ.J y w = (2 : ℝ) • X.j.J y (X.vec φ y e) - X.j.J y w := by
    rw [← neg_eq_iff_eq_neg.2 h3.symm.symm, h4, map_sub, map_smul]; abel
  rw [h5, h1, hφ.J_vec hy, hφ.J_vec hy, map_sub, two_mul, map_add, two_smul]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : P → AlmostComplexStructure E2 X.S} {V : Set P} {N : Set X.S}

variable (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m)

/-- **The operators `h ↦ ½ (P ∇h χ_p⁻¹ + K ∇h κ_p χ_p⁻¹) + A h`**, `p ∈ V`. -/
def IsShiftedOp (κ : P → AlmostComplexStructure E2 X.S) (V : Set P) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (T : V → (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m) : Prop :=
  ∀ (p : V) v, ∀ y ∉ W.pts, ∀ w, B.ev hℓ m y (T p v) w = (1 / 2 : ℝ) • (B.P y (X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y (shiftInv X.j (κ p) y w)) +
    B.K y (X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y ((κ p).J y (shiftInv X.j (κ p) y w)))) + A y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v) w

variable {hB hℓ m} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {T : V → (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m}

/-- The difference of two of the operators, in a coordinate. -/
theorem IsShiftedOp.sub_vec (hT : IsShiftedOp m hB hℓ κ V A T) (hi : ∀ p ∈ V, ∀ y, Injective (shiftJ X.j (κ p) y)) (p q : V) (v) {y : X.S} (hy : y ∉ W.pts) {φ : OpenPartialHomeomorph X.S ℂ} {c : X.S} (hφ : X.IsHolChart φ c) (hys : y ∈ φ.source) (e : ℂ) :
    B.ev hℓ m y ((T p - T q) v) (X.vec φ y e) = (1 / 2 : ℝ) • (B.P y (((X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y).comp (X.vec φ y)) (rd1 φ (κ p) y e - rd1 φ (κ q) y e)) -
      B.K y (((X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y).comp (X.vec φ y)) (Complex.I * (rd1 φ (κ p) y e - rd1 φ (κ q) y e)))) := by
  have e0 : B.ev hℓ m y ((T p - T q) v) (X.vec φ y e) = B.ev hℓ m y (T p v) (X.vec φ y e) - B.ev hℓ m y (T q v) (X.vec φ y e) := by
    rw [_root_.sub_apply, map_sub, _root_.sub_apply]
  rw [e0, hT p v y hy, hT q v y hy, (shiftInv_vec hφ hys (hi p p.2 y) e).2, (shiftInv_vec hφ hys (hi p p.2 y) e).1, (shiftInv_vec hφ hys (hi q q.2 y) e).2, (shiftInv_vec hφ hys (hi q q.2 y) e).1]
  simp only [ContinuousLinearMap.comp_apply, mul_sub, map_sub]
  module

/-- **Continuity for the operator norm.** -/
theorem continuous_shiftedOp (hT : IsShiftedOp m hB hℓ κ V A T) (hV : IsOpen V) (hs : ∀ p ∈ V, SmoothJ κ p) (hi : ∀ p ∈ V, ∀ y, Injective (shiftJ X.j (κ p) y)) (hN : IsOpen N) (hW : W.pts ⊆ N) (hκ : ∀ p ∈ V, ∀ z ∈ N, (κ p).J z = X.j.J z) : Continuous T := by
  classical
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  let S := (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m
  let f : P × S → (B.sp ℓ hℓ) m := fun x => if h : p₀.1 + x.1 ∈ V then (T ⟨_, h⟩ - T p₀) x.2 else 0
  have hsmall : ∃ ε > 0, ∀ x : P, ‖x‖ < ε → p₀.1 + x ∈ V := by
    have h1 : ∀ᶠ x : P in 𝓝 0, p₀.1 + x ∈ V := (continuous_const.add continuous_id).continuousAt.eventually (hV.mem_nhds (by simp))
    obtain ⟨ε, h2, h3⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨ε, h2, fun x hx => h3 x (mem_ball_zero_iff.2 hx)⟩
  obtain ⟨ε₀, hε₀, hin⟩ := hsmall
  have hf : ∀ y, SmoothFormAt B hℓ m f y := fun y => by
    by_cases hyN : y ∈ N
    · refine ⟨N, hN, hyN, 0, 1, one_pos, contDiffOn_const, fun x _ z hz => ?_⟩
      by_cases h : p₀.1 + x.1 ∈ V
      · have e : f x = (T ⟨_, h⟩ - T p₀) x.2 := dif_pos h
        rw [e]
        by_cases hzW : z ∈ W.pts
        · rw [(B.ev_mem_forms _).1.zero z hzW, (B.ev_mem_forms _).1.zero z hzW]
        · refine ContinuousLinearMap.ext fun w => ?_
          have e1 : shiftInv X.j (κ (p₀.1 + x.1)) z = shiftInv X.j (κ p₀) z := by
            have : shiftJ X.j (κ (p₀.1 + x.1)) z = shiftJ X.j (κ p₀) z := ContinuousLinearMap.ext fun v => by rw [shiftJ_eq_id (hκ _ h z hz), shiftJ_eq_id (hκ _ p₀.2 z hz)]
            rw [shiftInv, shiftInv, this]
          rw [_root_.sub_apply, map_sub, _root_.sub_apply, hT _ _ z hzW, hT _ _ z hzW]
          simp only [e1, hκ _ h z hz, hκ _ p₀.2 z hz, sub_self]
          exact (congrArg (fun L : E2 →L[ℝ] F => L w) (map_zero (B.ev hℓ m z))).symm
      · have e : f x = 0 := dif_neg h
        rw [e]; rfl
    · have hyW : y ∉ W.pts := fun h => hyN (hW h)
      obtain ⟨φ, c, hφ, hys, h0⟩ := Filler.exists_chart_ne W hyW
      -- the maps `χ⁻¹` in the coordinate
      let R : P × ℂ → ℂ →L[ℝ] ℂ := holRead X X φ φ (fun x : P × X.S => x.2) (fun x => shiftInv X.j (κ x.1) x.2)
      have hev : ∀ᶠ v in 𝓝 p₀.1, v ∈ V := hV.mem_nhds p₀.2
      have hR : ∀ᶠ x in 𝓝 (p₀.1, φ y), ContDiffAt ℝ ∞ R x :=
        contDiffAt_holRead (smoothTangent_shiftInv (τ := fun v : P => v) contDiff_id (hev.mono hs) (hev.mono hi)) (Eventually.of_forall fun _ => contMDiffAt_snd) hφ hφ hys hys
      obtain ⟨O, hO, hO0, V', hV', hyV', hOV⟩ : ∃ O, IsOpen O ∧ p₀.1 ∈ O ∧ ∃ V', IsOpen V' ∧ φ y ∈ V' ∧ O ×ˢ V' ⊆ {x | ContDiffAt ℝ ∞ R x} := by
        obtain ⟨O, V', h1, h2, h3, h4, h5⟩ := mem_nhds_prod_iff'.1 hR
        exact ⟨O, h1, h2, V', h3, h4, h5⟩
      have hRv : ∀ v z, z ∈ φ.source → R (v, φ z) = rd1 φ (κ v) z := fun v z hz => by simp only [R, holRead, φ.left_inv hz]; rfl
      let Vy : Set ℂ := V' ∩ (φ.target ∩ φ.symm ⁻¹' W.ptsᶜ)
      have hVy : IsOpen Vy := hV'.inter (φ.isOpen_inter_preimage_symm W.finite_pts.isClosed.isOpen_compl)
      have hyVy : φ y ∈ Vy := ⟨hyV', φ.map_source hys, by rw [mem_preimage, φ.left_inv hys]; exact hyW⟩
      let Δ : P × ℂ → ℂ := fun x => R x (-2 * Real.pi * x.2) - R (p₀.1, x.2) (-2 * Real.pi * x.2)
      let G₀ : P × ℂ × F × (ℂ →L[ℝ] F) → F := fun q => (1 / 2 : ℝ) • (B.P (φ.symm q.2.1) (q.2.2.2 (Δ (q.1, q.2.1))) - B.K (φ.symm q.2.1) (q.2.2.2 (Complex.I * Δ (q.1, q.2.1))))
      have hG : ContDiffOn ℝ ∞ G₀ (O ×ˢ Vy ×ˢ ball 0 1 ×ˢ univ) := fun q hq => ContDiffAt.contDiffWithinAt (by
        obtain ⟨q1, ⟨q2, q3, q4⟩, -, -⟩ := hq
        have a1 : ContDiffAt ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => R (q.1, q.2.1)) q := ContDiffAt.comp (g := R) q (hOV ⟨q1, q2⟩) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
        have a2 : ContDiffAt ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => R (p₀.1, q.2.1)) q := ContDiffAt.comp (g := R) q (hOV ⟨hO0, q2⟩) (contDiffAt_const.prodMk contDiffAt_snd.fst)
        have a3 : ContDiffAt ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => (-2 * Real.pi * q.2.1 : ℂ)) q := contDiffAt_const.mul contDiffAt_snd.fst
        have a4 : ContDiffAt ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => Δ (q.1, q.2.1)) q := (a1.clm_apply a3).sub (a2.clm_apply a3)
        have rd : ∀ {g : X.S → F →L[ℝ] F}, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ g (φ.symm q.2.1) → ContDiffAt ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => g (φ.symm q.2.1)) q := fun {g} hg =>
          ContDiffAt.comp (g := fun z : ℂ => g (φ.symm z)) (f := fun q : P × ℂ × F × (ℂ →L[ℝ] F) => q.2.1) q (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := g) q.2.1 hg (hφ.smooth_symm _ q3))) contDiffAt_snd.fst
        exact (((rd (B.P_coeff.smooth _ q4)).clm_apply (contDiffAt_snd.snd.snd.clm_apply a4)).sub ((rd (B.K_coeff.smooth _ q4)).clm_apply (contDiffAt_snd.snd.snd.clm_apply (contDiffAt_const.mul a4)))).const_smul (1 / 2 : ℝ))
      refine SmoothFormAt.of_chart (hB := hB) hyW hφ hys h0 hO hO0 one_pos hVy hyVy hG (ContinuousLinearMap.id ℝ (P × S)) φ.open_source hys ⟨ε₀, hε₀, fun x hx z hz hzW => ?_⟩
      have h : p₀.1 + x.1 ∈ V := hin _ ((norm_fst_le x).trans_lt hx)
      have e : f x = (T ⟨_, h⟩ - T p₀) x.2 := dif_pos h
      rw [e, NodedSurface.ds, hT.sub_vec hi _ _ _ hzW hφ hz]
      simp only [G₀, Δ, ContinuousLinearMap.id_apply, hRv _ z hz, φ.left_inv hz]
  -- continuity of the partial derivative
  obtain ⟨ε₁, hε₁, h1⟩ := exists_contDiffOn_of_smoothFormAt hf
  have h2 : ContinuousAt (fun x : P => (fderiv ℝ f (x, 0)).comp (ContinuousLinearMap.inr ℝ P S)) 0 := by
    have k1 : ContinuousAt (fderiv ℝ f) (0 : P × S) := ((h1.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt (ball_mem_nhds _ hε₁))
    have k2 : ContinuousAt (fun x : P => ((x, 0) : P × S)) 0 := (continuous_id.prodMk continuous_const).continuousAt
    exact (ContinuousAt.comp (g := fderiv ℝ f) (f := fun x : P => ((x, 0) : P × S)) k1 k2).clm_comp continuousAt_const
  have h3 : ∀ x : P, ‖x‖ < min ε₀ ε₁ → ∀ h : p₀.1 + x ∈ V, (fderiv ℝ f (x, 0)).comp (ContinuousLinearMap.inr ℝ P S) = T ⟨_, h⟩ - T p₀ := fun x hx h => by
    have k1 : DifferentiableAt ℝ f (x, 0) := (h1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]; exact hx.trans_le (min_le_right _ _))))).differentiableAt (by simp)
    have k2 := k1.hasFDerivAt.comp (0 : S) (hasFDerivAt_prodMk_right x (0 : S))
    have k3 : f ∘ (fun s : S => (x, s)) = fun s => (T ⟨_, h⟩ - T p₀) s := funext fun s => dif_pos h
    rw [k3] at k2
    exact k2.unique (T ⟨_, h⟩ - T p₀).hasFDerivAt
  have h4 : Tendsto (fun p : V => (p : P) - p₀) (𝓝 p₀) (𝓝 0) := by
    have h := (continuous_subtype_val.sub (continuous_const (y := (p₀ : P)))).tendsto p₀
    exact (congrArg (fun z => Tendsto (fun p : V => (p : P) - p₀) (𝓝 p₀) (𝓝 z)) (sub_self (p₀ : P))).mp h
  have h5 := (h2.tendsto.comp h4).add_const (T p₀)
  have h6 : (fderiv ℝ f ((0 : P), (0 : S))).comp (ContinuousLinearMap.inr ℝ P S) + T p₀ = T p₀ := by
    have k : p₀.1 + (0 : P) ∈ V := by rw [add_zero]; exact p₀.2
    have k' : (⟨_, k⟩ : V) = p₀ := Subtype.ext (add_zero _)
    rw [h3 0 (by rw [norm_zero]; exact lt_min hε₀ hε₁) k, k', sub_self, zero_add]
  rw [h6] at h5
  refine h5.congr' ?_
  filter_upwards [h4.eventually (Metric.ball_mem_nhds (0 : P) (lt_min hε₀ hε₁))] with p hp
  have k : p₀.1 + ((p : P) - p₀) ∈ V := by rw [add_sub_cancel]; exact p.2
  have k' : (⟨_, k⟩ : V) = p := Subtype.ext (add_sub_cancel _ _)
  change (fderiv ℝ f ((p : P) - p₀, 0)).comp (ContinuousLinearMap.inr ℝ P S) + T p₀ = T p
  rw [h3 _ (mem_ball_zero_iff.1 hp) k, k', sub_add_cancel]

end SFT.Orientation
