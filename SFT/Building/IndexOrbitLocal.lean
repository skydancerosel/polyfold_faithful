import SFT.Building.IndexOrbitAdd

/-!
# A frame near the additional points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`Z` is a finite set of regular points. Near `Z` the bundle has a smooth complex frame, and the term of order zero can be changed there such that the Cauchy–Riemann operator is `∂̄` in the frame.
For this operator a continuous solution of `D h = ξ`, with `ξ` smooth near `z` and the equation known only off `z`, is smooth near `z`.

* `NearFrame`, **`exists_nearFrame`**: smooth maps `E : F₀ → F`, `C : F → F₀` on the surface which are a frame and its inverse near `Z`, and `0` near the points with weights.
* `NearFrame.term`: the changed term; `isZeroOrder_term`, `term_near`: it is of order zero, and agrees with the given one near the points with weights.
* `NearFrame.cr_term`: near `Z` the operator is `E ∂̄ C`.
* `SmForm`: forms which are smooth near a point; **`NearFrame.regular`**: the regularity near a point of `Z`, with the equation on the punctured neighbourhood.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.EndSystem.EndBundle

noncomputable section

namespace SFT

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]

/-! ## 1. The frame -/

variable (F₀) in
/-- **A frame near the points of `Z`**, extended by smooth maps to the whole surface. -/
structure NearFrame (B : W.EndBundle F) (Z : Set X.S) where
  E : X.S → F₀ →L[ℝ] F
  C : X.S → F →L[ℝ] F₀
  smooth_E : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F₀ →L[ℝ] F) ∞ E
  smooth_C : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F₀) ∞ C
  cplx_E : ∀ y ∉ W.pts, ∀ v, B.K y (E y v) = E y (Complex.I • v)
  cplx_C : ∀ y ∉ W.pts, ∀ v, C y (B.K y v) = Complex.I • C y v
  inv : ∀ z ∈ Z, ∀ᶠ y in 𝓝 z, ∀ v, C y (E y v) = v
  proj : ∀ z ∈ Z, ∀ᶠ y in 𝓝 z, ∀ v, E y (C y v) = B.P y v
  zero : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, E y = 0

/-- The frame near one point, with support in a given neighbourhood. -/
theorem exists_nearFrame_one {B : W.EndBundle F} (hB : Global.Values F₀ B) {z : X.S} (hz : z ∉ W.pts) {U : Set X.S} (hU : U ∈ 𝓝 z) :
    ∃ (E : X.S → F₀ →L[ℝ] F) (C : X.S → F →L[ℝ] F₀), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F₀ →L[ℝ] F) ∞ E ∧ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F₀) ∞ C ∧
      (∀ y ∉ W.pts, ∀ v, B.K y (E y v) = E y (Complex.I • v)) ∧ (∀ y ∉ W.pts, ∀ v, C y (B.K y v) = Complex.I • C y v) ∧
      (∀ᶠ y in 𝓝 z, ∀ v, C y (E y v) = v) ∧ (∀ᶠ y in 𝓝 z, ∀ v, E y (C y v) = B.P y v) ∧ (∀ x ∉ U, ∀ᶠ y in 𝓝 x, E y = 0 ∧ C y = 0) := by
  obtain ⟨O, hO, hzO, -, h1⟩ := hB.exists_mdl (z := z) fun h => hz (Or.inl h)
  have hG := h1 hz
  set G := Global.Values.mdl F₀ B z with hGd
  let L : X.S → F →L[ℝ] F₀ := fun y => Global.lInv (G y) (B.K y)
  obtain ⟨χ, k1, k2, k3⟩ := exists_cut_one z (U := U ∩ (O ∩ W.ptsᶜ)) (inter_mem hU (inter_mem (hO.mem_nhds hzO) (EndSystem.eventually_notMem hz)))
  have hm : ∀ {y}, χ y ≠ 0 → y ∈ O ∧ y ∉ W.pts := fun {y} hy => (k3 (subset_tsupport _ hy)).2
  have hGL : ∀ y ∈ O, y ∉ W.pts → ∀ v, G y (L y v) = B.P y v := fun y hy hyW v => by
    rw [show G y (L y v) = -B.K y (B.K y v) from Global.lInv_right (hB.cx' hyW) (hG.inj y hy) (hG.cplx y hy) v, B.K_K y hyW, neg_neg]
  have hLG : ∀ y ∈ O, ∀ v, L y (G y v) = v := fun y hy v => Global.lInv_left (hG.inj y hy) (hG.cplx y hy) v
  have hLK : ∀ y ∈ O, y ∉ W.pts → ∀ v, L y (B.K y v) = Complex.I • L y v := fun y hy hyW v => by
    rw [← B.K_P y hyW, ← hGL y hy hyW, hG.cplx y hy, hLG y hy]
  have sL : ∀ y ∈ O, y ∉ W.pts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F₀) ∞ L y := fun y hy hyW => by
    have a1 := (Global.contDiffAt_lft (hG.inj y hy)).1.contMDiffAt.comp y (hG.smooth y hy)
    have a2 := B.K_coeff.smooth y hyW
    exact a1.clm_comp (a2.clm_comp a2).neg
  refine ⟨fun y => χ y • G y, fun y => χ y • L y, contMDiff_of_tsupport fun y hy => ?_, contMDiff_of_tsupport fun y hy => ?_, fun y hy v => ?_, fun y hy v => ?_, ?_, ?_, fun x hx => ?_⟩
  · exact (k1 y).smul (hG.smooth y (k3 (tsupport_smul_subset_left _ _ hy)).2.1)
  · obtain ⟨-, a1, a2⟩ := k3 (tsupport_smul_subset_left _ _ hy)
    exact (k1 y).smul (sL y a1 a2)
  · by_cases h : χ y = 0
    · simp [h]
    · change B.K y (χ y • G y v) = χ y • G y _
      rw [map_smul, hG.cplx y (hm h).1]
  · by_cases h : χ y = 0
    · simp [h]
    · change χ y • L y (B.K y v) = Complex.I • χ y • L y v
      rw [hLK y (hm h).1 hy, smul_comm]
  · filter_upwards [k2, hO.mem_nhds hzO] with y a1 a2 v
    rw [a1, one_smul, one_smul, hLG y a2]
  · filter_upwards [k2, hO.mem_nhds hzO, EndSystem.eventually_notMem hz] with y a1 a2 a3 v
    rw [a1, one_smul, one_smul, hGL y a2 a3]
  · filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hx (k3 h).1] with y hy
    have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [h0]

/-- **There is a frame near every finite set of regular points.** -/
theorem exists_nearFrame {B : W.EndBundle F} (hB : Global.Values F₀ B) {Z : Set X.S} (hZ : Z.Finite) (hd : Disjoint Z W.pts) : Nonempty (NearFrame F₀ B Z) := by
  classical
  have : Fintype Z := hZ.fintype
  have hU : ∀ z : Z, ((Z \ {z.1}) ∪ W.pts)ᶜ ∈ 𝓝 z.1 := fun z =>
    ((hZ.subset sdiff_subset).union W.finite_pts).isClosed.isOpen_compl.mem_nhds fun h => h.elim (fun h => h.2 rfl) fun h => disjoint_left.1 hd z.2 h
  choose E C h1 h2 h3 h4 h5 h6 h7 using fun z : Z => exists_nearFrame_one hB (fun h => disjoint_left.1 hd z.2 h) (hU z)
  have key : ∀ z : Z, ∀ᶠ y in 𝓝 z.1, (∑ i, E i y) = E z y ∧ (∑ i, C i y) = C z y := fun z => by
    have a1 : ∀ i : Z, ∀ᶠ y in 𝓝 z.1, i ≠ z → E i y = 0 ∧ C i y = 0 := fun i => by
      by_cases h : i = z
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (h7 i z.1 fun h' => h' (Or.inl ⟨z.2, fun h'' => h (Subtype.ext h''.symm)⟩)).mono fun _ h' _ => h'
    filter_upwards [Filter.eventually_all.2 a1] with y hy
    exact ⟨Finset.sum_eq_single z (fun i _ hi => (hy i hi).1) fun h => absurd (Finset.mem_univ _) h, Finset.sum_eq_single z (fun i _ hi => (hy i hi).2) fun h => absurd (Finset.mem_univ _) h⟩
  exact ⟨{
    E := fun y => ∑ i, E i y
    C := fun y => ∑ i, C i y
    smooth_E := contMDiff_finsetSum fun i _ => h1 i
    smooth_C := contMDiff_finsetSum fun i _ => h2 i
    cplx_E := fun y hy v => by simp only [_root_.sum_apply, map_sum, h3 _ y hy]
    cplx_C := fun y hy v => by simp only [_root_.sum_apply, Finset.smul_sum, h4 _ y hy]
    inv := fun z hz => by
      filter_upwards [key ⟨z, hz⟩, h5 ⟨z, hz⟩] with y a1 a2 v
      rw [a1.1, a1.2, a2]
    proj := fun z hz => by
      filter_upwards [key ⟨z, hz⟩, h6 ⟨z, hz⟩] with y a1 a2 v
      rw [a1.1, a1.2, a2]
    zero := fun x hx => by
      have a1 : ∀ i : Z, ∀ᶠ y in 𝓝 x, E i y = 0 := fun i => (h7 i x fun h => h (Or.inr hx)).mono fun _ h => h.1
      filter_upwards [Filter.eventually_all.2 a1] with y hy
      exact Finset.sum_eq_zero fun i _ => hy i }⟩

/-! ## 2. The changed term -/

namespace NearFrame

variable {B : W.EndBundle F} {Z : Set X.S} (𝓔 : NearFrame F₀ B Z) {A : X.S → F →L[ℝ] E2 →L[ℝ] F}

/-- `∂̄E`, applied to constant vectors. -/
def dE (y : X.S) : F₀ →L[ℝ] E2 →L[ℝ] F :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.compL ℝ E2 F F (B.P y) ∘L (X.d 𝓔.E y).flip + ContinuousLinearMap.compL ℝ E2 F F (B.K y) ∘L (X.d 𝓔.E y ∘L X.j.J y).flip)

lemma dE_apply (y : X.S) (v : F₀) (w : E2) : 𝓔.dE y v w = (1 / 2 : ℝ) • (B.P y (X.d 𝓔.E y w v) + B.K y (X.d 𝓔.E y (X.j.J y w) v)) := rfl

lemma dE_anti {y : X.S} (hy : y ∉ W.pts) (v : F₀) (w : E2) : 𝓔.dE y v (X.j.J y w) = -B.K y (𝓔.dE y v w) := by
  rw [dE_apply, dE_apply, J_J, map_smul, map_add, B.K_P y hy, B.K_K y hy, map_neg, _root_.neg_apply, map_neg, ← smul_neg]
  congr 1; abel

/-- **The changed term**: `A` far from `Z`, and `-(∂̄E) C` near `Z`; `χ` is `1` near `Z`. -/
def term (χ : X.S → ℝ) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (y : X.S) : F →L[ℝ] E2 →L[ℝ] F := (1 - χ y) • A y - 𝓔.dE y ∘L 𝓔.C y

lemma dE_zero {x : X.S} (hx : x ∈ W.pts) : ∀ᶠ y in 𝓝 x, 𝓔.dE y = 0 := by
  filter_upwards [(𝓔.zero x hx).eventually_nhds] with y hy
  have h1 : X.d 𝓔.E y = 0 := by
    have h2 : 𝓔.E =ᶠ[𝓝 y] fun _ => 0 := hy
    exact h2.mfderiv_eq.trans mfderiv_const
  ext v w
  rw [dE_apply, h1]; simp

/-- **Near the points with weights nothing is changed.** -/
theorem term_near {χ : X.S → ℝ} (h0 : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, χ y = 0) {x : X.S} (hx : x ∈ W.pts) : ∀ᶠ y in 𝓝 x, 𝓔.term χ A y = A y := by
  filter_upwards [𝓔.dE_zero hx, h0 x hx] with y a1 a2
  rw [term, a1, a2, sub_zero, one_smul, ContinuousLinearMap.zero_comp, sub_zero]

theorem isZeroOrder_term (hA : B.IsZeroOrder A) {χ : X.S → ℝ} (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ) (h0 : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, χ y = 0) : B.IsZeroOrder (𝓔.term χ A) where
  anti y hy u v := by
    change (1 - χ y) • A y u (X.j.J y v) - 𝓔.dE y (𝓔.C y u) (X.j.J y v) = -B.K y ((1 - χ y) • A y u v - 𝓔.dE y (𝓔.C y u) v)
    rw [hA.anti y hy, 𝓔.dE_anti hy, map_sub, map_smul, smul_neg]; abel
  smooth y hy := by
    obtain ⟨φ, hφ, h1⟩ := hA.smooth y hy
    have h2 : ∀ c : ℂ, ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀ →L[ℝ] F) ∞ (fun z => X.d 𝓔.E z (X.vec φ z c)) z := fun c => by
      filter_upwards [φ.open_source.mem_nhds hφ.1] with z hz
      exact smooth_vec (Eventually.of_forall fun w => 𝓔.smooth_E w) hφ hz c
    refine ⟨φ, hφ, ?_⟩
    have h3 : SmNear (fun z => (1 - χ z) • (ContinuousLinearMap.apply ℝ F (X.vec φ z 1) ∘L A z) -
        ((1 / 2 : ℝ) • (B.P z ∘L X.d 𝓔.E z (X.vec φ z 1) + B.K z ∘L X.d 𝓔.E z (X.vec φ z Complex.I))) ∘L 𝓔.C z) y := by
      filter_upwards [h1, h2 1, h2 Complex.I, smNear_coeff B.P_coeff hy, smNear_coeff B.K_coeff hy] with z a1 a2 a3 a4 a5
      exact (((contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (c := (1 : ℝ))).sub (hχ z)).smul a1).sub (((contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul ((a4.clm_comp a2).add (a5.clm_comp a3))).clm_comp (𝓔.smooth_C z))
    refine h3.congr ?_
    filter_upwards [φ.open_source.mem_nhds hφ.1] with z hz
    ext u
    change (1 - χ z) • A z u (X.vec φ z 1) - 𝓔.dE z (𝓔.C z u) (X.vec φ z 1) = _
    rw [dE_apply, hφ.J_vec hz, mul_one]; rfl
  bdd x hx := by
    obtain ⟨φ, hφ, h1, h2⟩ := hA.bdd x hx
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (𝓔.term_near (A := A) h0 hx)
    have e : ∀ p : ℝ × ℝ, s ≤ p.1 → ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p) = ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L 𝓔.term χ A (X.polar φ p) :=
      fun p hp => by rw [show 𝓔.term χ A (X.polar φ p) = A (X.polar φ p) from (hs p hp).2]
    exact ⟨φ, hφ, h1.congr (s₁ := s) e, fun h k m => (h2 h k m).congr (s₁ := s) e⟩

/-- **In the frame the changed operator is `∂̄`.** -/
theorem cr_term {χ : X.S → ℝ} {y : X.S} (hy : y ∉ W.pts) (hχ : χ y = 1) (h1 : ∀ᶠ x in 𝓝 y, ∀ v, 𝓔.E x (𝓔.C x v) = B.P x v) {h : X.S → F} (h2 : ∀ᶠ x in 𝓝 y, B.P x (h x) = h x)
    (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h y) : B.cr (𝓔.term χ A) h y = 𝓔.E y ∘L (triv W F₀).dbar (fun x => 𝓔.C x (h x)) y := by
  have hE := (𝓔.smooth_E y).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀) (fun x => 𝓔.C x (h x)) y := ((𝓔.smooth_C y).mdifferentiableAt (by simp)).clm_apply hh
  have e1 : h =ᶠ[𝓝 y] fun x => 𝓔.E x (𝓔.C x (h x)) := by
    filter_upwards [h1, h2] with x a1 a2
    rw [a1, a2]
  have e2 : X.d h y = X.d (fun x => 𝓔.E x (𝓔.C x (h x))) y := e1.mfderiv_eq
  have hPE : ∀ v, B.P y (𝓔.E y v) = 𝓔.E y v := fun v => by
    have h3 : B.K y (B.K y (𝓔.E y v)) = -𝓔.E y v := by rw [𝓔.cplx_E y hy, 𝓔.cplx_E y hy, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
    rw [B.K_K y hy] at h3
    exact neg_injective h3
  ext w
  rw [cr_off _ _ hy, ContinuousLinearMap.comp_apply, _root_.add_apply, dbar_apply B _ hy, dbar_apply (triv W F₀) _ hy, e2, d_clm hE hf, d_clm hE hf, triv_P, triv_K]
  change _ + ((1 - χ y) • A y (h y) w - 𝓔.dE y (𝓔.C y (h y)) w) = _
  rw [hχ, sub_self, zero_smul, dE_apply]
  simp only [map_add, map_smul, hPE, 𝓔.cplx_E y hy, smul_add]
  abel

end NearFrame

/-! ## 3. Regularity -/

/-- **The form is smooth near `z`**, after a change of its value at `z`. -/
def SmForm (ξ : X.S → E2 →L[ℝ] F) (z : X.S) : Prop := ∃ φ, X.IsHolChart φ z ∧ ∃ r : X.S → F, SmNear r z ∧ ∀ᶠ y in 𝓝[≠] z, ξ y (X.vec φ y 1) = r y

/-- Regularity of `∂̄` near a point. -/
theorem smNear_of_dbar [Nonempty X.S] {f : X.S → F₀} {z : X.S} (hc : ContinuousAt f z) (hd : ∀ᶠ y in 𝓝[≠] z, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀) f y)
    (hs : SmForm ((triv W F₀).dbar f) z) : SmNear f z := by
  obtain ⟨φ, hφ, r, h1, h2⟩ := hs
  have hψ : X.IsHolChart (ctr (X := X.conn) z) z := (ctr_hol (X := X.conn) z).isHolChart (mem_ctr (X := X.conn) z) (ctr_self (X := X.conn) z)
  set ψ := ctr (X := X.conn) z
  have h3 : ∀ᶠ y in 𝓝[≠] z, y ∉ W.pts := EndSystem.eventually_ne_notMem (W := W) z
  -- the coefficient in the coordinate `ψ`
  let r' : X.S → F₀ := fun y => (starRingEnd ℂ) (X.dφ φ y (X.vec ψ y 1)) • r y
  have hr' : SmNear r' z := by
    filter_upwards [h1, φ.open_source.mem_nhds hφ.1, ψ.open_source.mem_nhds hψ.1] with y a1 a2 a3
    exact smooth_csmul (smooth_conj (hφ.smooth_factor hψ a2 a3 (contMDiffAt_const (c := (1 : ℂ))))) a1
  obtain ⟨k, hk, hk'⟩ := exists_dbarS_near (X := X.conn) (ctr_hol (X := X.conn) z) (mem_ctr (X := X.conn) z) (s := r') hr'
  have hk1 : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀) ∞ k y := hk
  have hol : HolAtW (X := X.conn) (fun y => f y - k y) z := by
    refine holAtW_of_dbar_zero (X := X.conn) (ctr_hol (X := X.conn) z) (mem_ctr (X := X.conn) z) (hc.sub hk1.self_of_nhds.continuousAt) ?_
    filter_upwards [h3, h2, nhdsWithin_le_nhds hk', nhdsWithin_le_nhds hk1, nhdsWithin_le_nhds (ψ.open_source.mem_nhds hψ.1), nhdsWithin_le_nhds (φ.open_source.mem_nhds hφ.1), hd]
      with y a1 a2 a3 a4 a5 a6 a7
    have b1 := (hψ.d_vec a5 a7).differentiableAt
    have b2 := (hψ.d_vec a5 (a4.mdifferentiableAt (by simp))).differentiableAt
    refine ⟨b1.sub b2, ?_⟩
    have b3 := dbar_vec hψ a5 a1 a7
    have b4 : (triv W F₀).dbar f y (X.vec ψ y 1) = r' y := by
      rw [← hφ.vec_dφ a6 (X.vec ψ y 1), form_vec ((triv W F₀).isForm_dbar f) hφ a6 a1, a2]
    refine (dbarW_sub b1 b2).trans ?_
    change surfaceDbar (X := X.conn) ψ f y - surfaceDbar (X := X.conn) ψ k y = 0
    rw [← b3, b4, a3, sub_self]
  have h4 : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀) ∞ (fun y => f y - k y) y := hol.smoothNear
  filter_upwards [h4, hk1] with y a1 a2
  exact (a1.add a2).congr_of_eventuallyEq (Eventually.of_forall fun y => (sub_add_cancel (f y) (k y)).symm)

/-- The image of a smooth form under a smooth map is smooth. -/
lemma SmForm.map {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {ξ : X.S → E2 →L[ℝ] V} {ξ' : X.S → E2 →L[ℝ] V'} {z : X.S}
    {T : X.S → V →L[ℝ] V'} (h : SmForm ξ z) (hT : SmNear T z) (e : ∀ᶠ y in 𝓝[≠] z, ξ' y = T y ∘L ξ y) : SmForm ξ' z := by
  obtain ⟨φ, hφ, r, h1, h2⟩ := h
  refine ⟨φ, hφ, fun y => T y (r y), hT.apply h1, ?_⟩
  filter_upwards [h2, e] with y a1 a2
  rw [a2, ← a1]; rfl

lemma nhds_of_punctured {z : X.S} {p : X.S → Prop} (h : ∀ᶠ y in 𝓝[≠] z, p y) : ∀ᶠ y in 𝓝[≠] z, ∀ᶠ x in 𝓝 y, p x := by
  obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hzU), self_mem_nhdsWithin] with y h1 h2
  filter_upwards [hUo.mem_nhds h1, isOpen_compl_singleton.mem_nhds h2] with x a1 a2 using hU a1 a2

/-- **Regularity near a point of `Z`**: a continuous section `h` with `D h = ξ` on a punctured neighbourhood of `z`, for a form `ξ` which is smooth near `z`, is smooth near `z`. -/
theorem NearFrame.regular [Nonempty X.S] {B : W.EndBundle F} {Z : Set X.S} (𝓔 : NearFrame F₀ B Z) {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {z : X.S} (hz : z ∈ Z) {χ : X.S → ℝ} (hχ : ∀ᶠ y in 𝓝 z, χ y = 1)
    {h : X.S → F} (hc : ContinuousAt h z) (hP : ∀ᶠ y in 𝓝[≠] z, B.P y (h y) = h y) (hd : ∀ᶠ y in 𝓝[≠] z, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h y)
    (hs : SmForm (B.cr (𝓔.term χ A) h) z) : SmNear h z := by
  have h3 : ∀ᶠ y in 𝓝[≠] z, y ∉ W.pts := EndSystem.eventually_ne_notMem (W := W) z
  have hf : SmNear (fun x => 𝓔.C x (h x)) z := by
    refine smNear_of_dbar (W := W) ((𝓔.smooth_C z).continuousAt.clm_apply hc) (hd.mono fun y hy => ((𝓔.smooth_C y).mdifferentiableAt (by simp)).clm_apply hy) ?_
    refine hs.map (Eventually.of_forall fun y => 𝓔.smooth_C y) ?_
    filter_upwards [h3, nhdsWithin_le_nhds hχ, nhdsWithin_le_nhds (𝓔.proj z hz).eventually_nhds, nhds_of_punctured hP, hd, nhdsWithin_le_nhds (𝓔.inv z hz)] with y a1 a2 a3 a4 a5 a6
    rw [𝓔.cr_term a1 a2 a3 a4 a5]
    ext w; exact (a6 _).symm
  have e : ∀ᶠ y in 𝓝[≠] z, h y = 𝓔.E y (𝓔.C y (h y)) := by
    filter_upwards [hP, nhdsWithin_le_nhds (𝓔.proj z hz)] with y a1 a2
    rw [a2, a1]
  have hg : SmNear (fun y => 𝓔.E y (𝓔.C y (h y))) z := SmNear.apply (Eventually.of_forall fun y => 𝓔.smooth_E y) hf
  have ez : h z = 𝓔.E z (𝓔.C z (h z)) := by
    by_cases hb : (𝓝[≠] z).NeBot
    · exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) ((hg.self_of_nhds.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (e.mono fun _ h => h.symm))
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart z
      obtain ⟨s, hs⟩ := hφ.exists_polar_mem (U := ∅) (by rw [not_neBot.1 hb]; exact mem_bot)
      exact ((hs (s, 0) le_rfl).2).elim
  refine hg.congr ?_
  filter_upwards [eventually_nhdsWithin_iff.1 e] with y hy
  by_cases h' : y = z
  · rw [h']; exact ez
  · exact hy h'

end SFT
