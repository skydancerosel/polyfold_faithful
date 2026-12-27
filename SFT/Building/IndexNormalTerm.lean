import SFT.Building.IndexSpliceSurface

/-!
# A term of order zero with prescribed loops at the punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`Φ` is a frame near a puncture `x`, in which `2 (∂̄ + A)(∂_s)` is `∂_s + J ∂_t + S(t)` up to decaying terms. For a second loop `S'` of symmetric maps and a cut-off function `χ`, `χ = 1` near `x`,

  `E = ½ χ Λ (S'(t) - S(t)) Λ⁻¹` on `∂_s`,

continued to an anti-linear form. Then `A + E` has the loop `S'` in the frame `Φ`, and it is equal to `A` off the support of `χ`.

* `Frame.exTerm`: the term `E`; `Frame.exTerm_ds`: its value on `∂_s`.
* **`IsZeroOrder.add_exTerm`**: `A + E` is a term of order zero.
* **`Frame.rest_exTerm`**: the asymptotic form of `A + E`.
* **`exists_exchange`**: there is a term of order zero `A'` with the loop `S'` in the frame and `A' = A` off an arbitrary neighbourhood of `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {B : W.EndBundle F} {A A₁ : X.S → F →L[ℝ] E2 →L[ℝ] F}

namespace Frame

variable (Φ : B.Frame V A)

/-- The coordinate `t` of a point of the chart. -/
def ang (y : X.S) : ℝ := (SFT.cyl (Φ.φ y)).2

/-- `½ Λ (S'(t) - S(t)) Λ⁻¹`. -/
def exCoef (S' : SmLoop V) (y : X.S) : F →L[ℝ] F := (1 / 2 : ℝ) • (Φ.Λ y ∘L ((S'.1 (Φ.ang y : S¹) - Φ.S (Φ.ang y : S¹)) ∘L Φ.Λ' y))

/-- **The term which changes the loop `S` into `S'`.** -/
def exTerm (χ : X.S → ℝ) (S' : SmLoop V) (y : X.S) : F →L[ℝ] E2 →L[ℝ] F := χ y • (B.antiForm Φ.φ y ∘L Φ.exCoef S' y)

lemma exTerm_off {χ : W.Cut Φ.U} (S' : SmLoop V) {y : X.S} (hy : y ∉ tsupport χ.χ) : Φ.exTerm χ.χ S' y = 0 := by
  rw [exTerm, image_eq_zero_of_notMem_tsupport hy, zero_smul]

lemma exTerm_near_zero {χ : W.Cut Φ.U} (S' : SmLoop V) {y : X.S} (hy : y ∉ tsupport χ.χ) : ∀ᶠ z in 𝓝 y, Φ.exTerm χ.χ S' z = 0 := by
  filter_upwards [(isClosed_tsupport χ.χ).isOpen_compl.mem_nhds hy] with z hz using Φ.exTerm_off S' hz

/-- The value on `∂_s`. -/
lemma exTerm_ds {χ : W.Cut Φ.U} (S' : SmLoop V) {y : X.S} (hU : y ∈ Φ.U) (hy : y ∉ W.pts) :
    ContinuousLinearMap.apply ℝ F (X.ds Φ.φ y) ∘L Φ.exTerm χ.χ S' y = χ.χ y • Φ.exCoef S' y := by
  ext1 u
  change χ.χ y • B.antiForm Φ.φ y (Φ.exCoef S' y u) (X.ds Φ.φ y) = χ.χ y • Φ.exCoef S' y u
  rw [antiForm_ds B Φ.hφ (Φ.sub hU) (Φ.ne_zero hU hy), exCoef, _root_.smul_apply, map_smul]
  exact congrArg (fun v => χ.χ y • (1 / 2 : ℝ) • v) (Φ.proj_frame hU hy _)

lemma smooth_loop (S' : SmLoop V) {y : X.S} (hU : y ∈ Φ.U) (hy : y ∉ W.pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun y => S'.1 (Φ.ang y : S¹)) y :=
  contMDiffAt_cyl (G := fun q : ℝ × ℝ => S'.1 (q.2 : S¹)) (Φ.hφ.smooth y (Φ.sub hU)) (Φ.ne_zero hU hy) (ContDiff.comp S'.2.2 contDiff_snd).contMDiff fun _ t => by
    rw [AddCircle.coe_add_period]

lemma smooth_exCoef (S' : SmLoop V) {y : X.S} (hU : y ∈ Φ.U) (hy : y ∉ W.pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ (Φ.exCoef S') y :=
  (contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul
    ((Φ.smooth y hU hy).clm_comp (((Φ.smooth_loop S' hU hy).sub (Φ.smooth_loop Φ.loop hU hy)).clm_comp (Φ.smooth' y hU hy)))

/-- For large `s` the angle of the point `(s, t)` is `t`. -/
lemma loop_polar (S' : C(S¹, V →L[ℝ] V)) {p : ℝ × ℝ} (hp : expPolar p ∈ Φ.φ.target) : S' (Φ.ang (X.polar Φ.φ p) : S¹) = S' (p.2 : S¹) := by
  rw [ang, NodedSurface.polar, Φ.φ.right_inv hp]
  exact per_cyl (G := fun q : ℝ × ℝ => S' (q.2 : S¹)) (fun _ t => by rw [AddCircle.coe_add_period]) p

lemma bdd_exCoef (S' : SmLoop V) (hx : Φ.x ∈ W.pts) : BddEnd fun p => Φ.exCoef S' (X.polar Φ.φ p) := by
  obtain ⟨s, hs⟩ := Φ.exists_ge (U := univ) Filter.univ_mem
  have h1 : BddEnd fun p : ℝ × ℝ => S'.1 (p.2 : S¹) - Φ.S (p.2 : S¹) := bddEnd_loop (w := fun t : ℝ => S'.1 (t : S¹) - Φ.S (t : S¹)) (S'.2.2.sub Φ.smooth_S) fun t => by
    rw [AddCircle.coe_add_period]
  have h2 := ((Φ.bdd hx).bilin (ContinuousLinearMap.compL ℝ F V F) (h1.bilin (ContinuousLinearMap.compL ℝ F V V) (Φ.bdd' hx))).clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (F →L[ℝ] F))
  refine h2.congr (s₁ := s) fun p hp => ?_
  rw [exCoef, Φ.loop_polar _ (hs p hp).1, Φ.loop_polar _ (hs p hp).1]; rfl

end Frame

/-- **`A₁ + E` is a term of order zero.** -/
theorem IsZeroOrder.add_exTerm (hA : B.IsZeroOrder A₁) (Φ : B.Frame V A) (hΓ : Φ.x ∈ W.Γ) (χ : W.Cut Φ.U) (S' : SmLoop V) :
    B.IsZeroOrder (A₁ + Φ.exTerm χ.χ S') where
  anti y hy u v := by
    simp only [Pi.add_apply, _root_.add_apply, hA.anti y hy, map_add]
    by_cases hs : y ∈ tsupport χ.χ
    · have h1 : Φ.exTerm χ.χ S' y u (X.j.J y v) = -B.K y (Φ.exTerm χ.χ S' y u v) := by
        change χ.χ y • B.antiForm Φ.φ y (Φ.exCoef S' y u) (X.j.J y v) = -B.K y (χ.χ y • B.antiForm Φ.φ y (Φ.exCoef S' y u) v)
        rw [antiForm_anti B hy Φ.hφ (Φ.sub (χ.supp hs)), map_smul, smul_neg]
      rw [h1]; abel
    · rw [Φ.exTerm_off S' hs]; simp
  smooth y hy := by
    obtain ⟨φ', hφ', h1⟩ := hA.smooth y hy
    refine ⟨φ', hφ', ?_⟩
    by_cases hs : y ∈ tsupport χ.χ
    · filter_upwards [h1, Φ.isOpen.mem_nhds (χ.supp hs), EndSystem.eventually_notMem hy, φ'.open_source.mem_nhds hφ'.1] with z h2 hU hz hz'
      let l : X.S → ℂ := fun z => (-2 * Real.pi * Φ.φ z)⁻¹ * X.dφ Φ.φ z (X.vec φ' z 1)
      have hl : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ l z := by
        have h3 := (smooth_ds Φ.hφ (Φ.sub hU)).self_of_nhds
        have h4 : (-2 * Real.pi * Φ.φ z : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) (Φ.ne_zero hU hz)
        have h5 : ContDiffAt ℝ ∞ (fun w : ℂ => w⁻¹) (-2 * Real.pi * Φ.φ z) := contDiffAt_inv ℝ h4
        have h6 := h5.contMDiffAt.comp z h3
        have h7 := Φ.hφ.smooth_factor hφ' (Φ.sub hU) hz' (contMDiffAt_const (c := (1 : ℂ)))
        exact (((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.contMDiffAt).comp z h6).clm_apply h7
      have hE : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ (fun z => χ.χ z • (((l z).re • B.P z - (l z).im • B.K z) ∘L Φ.exCoef S' z)) z :=
        (χ.smooth z).smul ((((Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp z hl).smul (B.P_coeff.smooth z hz)).sub
          ((Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp z hl).smul (B.K_coeff.smooth z hz))).clm_comp (Φ.smooth_exCoef S' hU hz))
      exact h2.add hE
    · filter_upwards [h1, (Φ.exTerm_near_zero S' hs).eventually_nhds] with z h2 h3
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [h3] with w hw
      rw [Pi.add_apply, hw, add_zero]
  bdd x hx := by
    by_cases hxx : x = Φ.x
    · subst hxx
      obtain ⟨φ', hφ', -, h2⟩ := hA.bdd _ hx
      refine ⟨Φ.φ, Φ.hφ, ?_, fun h => absurd hΓ h⟩
      by_cases hs : Φ.x ∈ tsupport χ.χ
      · obtain ⟨s, hs⟩ := Φ.exists_ge (Filter.inter_mem (Φ.isOpen.mem_nhds (χ.supp hs)) (χ.near _ hx))
        refine ((hA.bdd_any hx Φ.hφ).add ((Φ.bdd_exCoef S' hx).clm (χ.χ Φ.x • ContinuousLinearMap.id ℝ (F →L[ℝ] F)))).congr (s₁ := s) fun p hp => ?_
        obtain ⟨-, ⟨h3, h4⟩, h5⟩ := hs p hp
        have h4' : χ.χ (X.polar Φ.φ p) = χ.χ Φ.x := h4
        have h6 := Φ.exTerm_ds (χ := χ) S' h3 h5
        rw [h4'] at h6
        change _ + χ.χ Φ.x • Φ.exCoef S' (X.polar Φ.φ p) = _
        rw [← h6, Pi.add_apply, ContinuousLinearMap.comp_add]
      · obtain ⟨s, hs'⟩ := Φ.exists_ge (Φ.exTerm_near_zero S' hs)
        refine (hA.bdd_any hx Φ.hφ).congr (s₁ := s) fun p hp => ?_
        have h3 : Φ.exTerm χ.χ S' (X.polar Φ.φ p) = 0 := (hs' p hp).2.1
        rw [Pi.add_apply, h3, add_zero]
    · obtain ⟨φ, hφ, h1, h2⟩ := hA.bdd x hx
      obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (Φ.exTerm_near_zero (χ := χ) S' fun h => hxx (Φ.pt x (χ.supp h) hx))
      have e : ∀ p : ℝ × ℝ, s ≤ p.1 → ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A₁ (X.polar φ p) =
          ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L (A₁ + Φ.exTerm χ.χ S') (X.polar φ p) := fun p hp => by
        have h3 : Φ.exTerm χ.χ S' (X.polar φ p) = 0 := (hs p hp).2
        rw [Pi.add_apply, h3, add_zero]
      exact ⟨φ, hφ, h1.congr e, fun hΓ' k m => (h2 hΓ' k m).congr e⟩

namespace Frame

variable (Φ : B.Frame V A)

/-- **The asymptotic form of `A + E`**: the loop is `S'`, if `χ = 1` near `x`; here `A₁` is a term with the same limit as `A`. -/
theorem rest_exTerm (hx : Φ.x ∈ W.pts) (hU : Φ.x ∈ Φ.U) {χ : W.Cut Φ.U} (h1 : χ.χ Φ.x = 1) (S' : SmLoop V)
    (hr : ∀ k m, P1WiEnd k (W.w m Φ.x) fun p => zoOf B A₁ Φ.φ Φ.Λ Φ.Λ' (X.polar Φ.φ p) - Φ.S (p.2 : S¹)) (k m : ℕ) :
    P1WiEnd k (W.w m Φ.x) fun p => zoOf B (A₁ + Φ.exTerm χ.χ S') Φ.φ Φ.Λ Φ.Λ' (X.polar Φ.φ p) - S'.1 (p.2 : S¹) := by
  obtain ⟨s, hs⟩ := Φ.exists_ge (Filter.inter_mem (Φ.isOpen.mem_nhds hU) (χ.near _ hx))
  refine (hr k m).congr (s₁ := s) fun p hp => ?_
  obtain ⟨h2, ⟨h3, h4⟩, h5⟩ := hs p hp
  have h4' : χ.χ (X.polar Φ.φ p) = 1 := h4.trans h1
  have h6 := Φ.exTerm_ds (χ := χ) S' h3 h5
  rw [h4', one_smul] at h6
  ext1 v
  have h7 : zoOf B (A₁ + Φ.exTerm χ.χ S') Φ.φ Φ.Λ Φ.Λ' (X.polar Φ.φ p) v = zoOf B A₁ Φ.φ Φ.Λ Φ.Λ' (X.polar Φ.φ p) v +
      (2 : ℝ) • Φ.Λ' (X.polar Φ.φ p) (Φ.exCoef S' (X.polar Φ.φ p) (Φ.Λ (X.polar Φ.φ p) v)) := by
    rw [← h6]
    simp only [zoOf, ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply, Pi.add_apply, ContinuousLinearMap.apply_apply, map_add, map_smul, smul_add]
    abel
  have h8 : (2 : ℝ) • Φ.Λ' (X.polar Φ.φ p) (Φ.exCoef S' (X.polar Φ.φ p) (Φ.Λ (X.polar Φ.φ p) v)) = S'.1 (p.2 : S¹) v - Φ.S (p.2 : S¹) v := by
    rw [exCoef, Φ.loop_polar _ h2, Φ.loop_polar _ h2]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply, map_smul, Φ.inv _ h3 h5, smul_smul]
    norm_num
  rw [_root_.sub_apply, _root_.sub_apply, h7, h8]; abel

end Frame

/-- **A term of order zero with a prescribed loop at a puncture**, equal to `A` off a given neighbourhood `N` of the puncture. -/
theorem exists_exchange (hA : B.IsZeroOrder A) (Φ : B.Frame V A) (hΓ : Φ.x ∈ W.Γ) (hU : Φ.x ∈ Φ.U) (S' : SmLoop V) {N : Set X.S} (hN : N ∈ 𝓝 Φ.x) :
    ∃ A' : X.S → F →L[ℝ] E2 →L[ℝ] F, B.IsZeroOrder A' ∧ (∀ y ∉ N, A' y = A y) ∧ (∀ x ∈ W.pts, x ≠ Φ.x → DecaysAt W (A' - A) x) ∧
      ∀ k m, P1WiEnd k (W.w m Φ.x) fun p => zoOf B A' Φ.φ Φ.Λ Φ.Λ' (X.polar Φ.φ p) - S'.1 (p.2 : S¹) := by
  have hx : Φ.x ∈ W.pts := Or.inl hΓ
  obtain ⟨χ₀, h1⟩ := W.exists_cut (C := {Φ.x}) isClosed_singleton (Φ.isOpen.inter isOpen_interior) (singleton_subset_iff.2 ⟨hU, mem_interior_iff_mem_nhds.2 hN⟩)
  let χ : W.Cut Φ.U := ⟨χ₀.χ, χ₀.smooth, χ₀.supp.trans inter_subset_left, χ₀.near⟩
  refine ⟨A + Φ.exTerm χ.χ S', hA.add_exTerm Φ hΓ χ S', fun y hy => ?_, fun x hxW hxx => decaysAt_of_zero ?_, Φ.rest_exTerm hx hU (χ := χ) (h1 _ rfl) S' (Φ.rest hx)⟩
  · rw [Pi.add_apply, Φ.exTerm_off (χ := χ) S' fun h => hy (interior_subset (χ₀.supp h).2), add_zero]
  · filter_upwards [Φ.exTerm_near_zero (χ := χ) S' fun h => hxx (Φ.pt x (χ.supp h) hxW)] with y hy
    rw [Pi.sub_apply, Pi.add_apply, hy, add_zero, sub_self]

end SFT.EndSystem.EndBundle
