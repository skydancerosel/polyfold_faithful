import SFT.Orientation.CoefLimit
import SFT.Orientation.PairEnds
import SFT.Orientation.BuildingFrames
import SFT.Orientation.NeckFrameModel
import SFT.Building.NeckPatch
import SFT.Building.FormsAlong

/-!
# The operator in a neck, read in the frames at the two ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §18.3 and §22; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5 (for nodes).

The filled operator of a building near a stable map with necks contains in each neck an operator `N_v` of order zero, given in a chart along the periodic orbit. In the frames at the two ends of the neck it is, up to an operator with small norm, the operator of the model.

* `EndRes`: the restriction `r'` of the forms to an end, with values in the frame; `exists_endRes`; `EndRes.pairQ`: the restriction for a pair.
* `frame_lim`: `L Λ → G` implies `G⁻¹ L Λ → 1` and `Λ' L' G → 1`.
* **`tendsto_neck_frame`**: `‖r' (η' N_{v_i} ρ) e - B_{R_i}⁻¹ N B_{R_i}‖ → 0` if the lengths `2 R_i` tend to `∞`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsCoef IsCoefMat IsSymm IsLoopSmooth kerLoops SmLoop DomBy isCoef_of_s)
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff reflH IsCutoff glLength glTwist)
open SFT.Glue SFT.Filler
open SFT.Orbit (vecE CRData)
open SFT.Fredholm (Frame)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 1. Rotated coordinates -/

/-- The field `∂_s` does not depend on the rotation. -/
theorem ds_rotChart {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) (ϑ : ℝ) {y : X.S} (hy : y ∈ φ.source) : X.ds (rotChart ϑ φ) y = X.ds φ y := by
  set c := Complex.exp (2 * Real.pi * (ϑ * Complex.I)) with hc
  have c0 : c ≠ 0 := Complex.exp_ne_zero _
  have e1 : (rotChart ϑ φ) y = c * φ y := rfl
  have e2 : ((rotChart ϑ φ).symm : ℂ → X.S) = φ.symm ∘ fun w => c⁻¹ * w := funext fun w => by
    change φ.symm (((Units.mk0 c c0)⁻¹ : ℂˣ) * w) = _
    rw [Units.val_inv_eq_inv_val]; rfl
  have e3 : c⁻¹ * (c * φ y) = φ y := by rw [← mul_assoc, inv_mul_cancel₀ c0, one_mul]
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (c⁻¹ * (c * φ y)) (X.vec φ y) := by
    rw [e3]; exact ((hφ.smooth_symm _ (φ.map_source hy)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => c⁻¹ * w) (c * φ y) (ContinuousLinearMap.mul ℝ ℂ c⁻¹) := (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.mul ℝ ℂ c⁻¹)).hasMFDerivAt
  have h3 := (h1.comp (c * φ y) h2).mfderiv
  have h4 : X.vec (rotChart ϑ φ) y = X.vec φ y ∘L ContinuousLinearMap.mul ℝ ℂ c⁻¹ := by
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ((rotChart ϑ φ).symm : ℂ → X.S) (c * φ y) = _
    rw [e2]; exact h3
  rw [NodedSurface.ds, NodedSurface.ds, h4, e1]
  change X.vec φ y (c⁻¹ * (-2 * Real.pi * (c * φ y))) = _
  congr 1
  field_simp

/-! ## 2. The restriction of the forms -/

section One

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ℓ m : ℕ}

/-- **The restriction `r'` of the forms to one puncture**, `r' ξ = 2 χ Λ' ξ(∂_s)`. -/
structure EndRes (Φ : B.Frame V A) (C : Φ.EndCut) (hℓ : 2 ≤ ℓ) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) where
  q : (B.sp ℓ hℓ) m →L[ℝ] Mdl.Sp V (ℓ + m) hδ
  q_apply : ∀ ξ p, Mdl.val (show 2 ≤ ℓ + m by omega) (q ξ) p = Frame.rd Φ.φ (fun y => (2 * C.χ.χ y) • Φ.Λ' y (B.ev hℓ m y ξ (X.ds Φ.φ y))) p

theorem exists_endRes (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ) {Φ : B.Frame V A} (C : Φ.EndCut) (hΓ : Φ.x ∈ W.Γ) (hU : Φ.x ∈ Φ.U) {δ : ℝ} (hδ : 0 ≤ δ) (eδ : W.w m Φ.x = δ) : Nonempty (EndRes Φ C hℓ m hδ) := by
  subst eδ
  obtain ⟨M⟩ := Φ.nonempty_endMaps C hB hℓ m hΓ hU
  exact ⟨⟨M.rF, M.rF_apply⟩⟩

variable {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {δ : ℝ} {hδ : 0 ≤ δ} {Φ : B.Frame V A} {C : Φ.EndCut}

/-- **The cut-off function can be taken with the value `1` at the puncture.** -/
theorem exists_endCut_one (C : Φ.EndCut) : ∃ C' : Φ.EndCut, C'.χ.χ Φ.x = 1 ∧ tsupport C'.χ.χ = tsupport C.χ.χ := by
  have h := C.sq Φ.x
  rw [C.at_x, mul_zero, zero_add] at h
  rcases mul_self_eq_one_iff.1 h with h1 | h1
  · exact ⟨C, h1, rfl⟩
  have e : tsupport (fun y => -C.χ.χ y) = tsupport C.χ.χ := by
    simp only [tsupport, Function.support_fun_neg]
  exact ⟨⟨⟨fun y => -C.χ.χ y, C.χ.smooth.neg, e.subset.trans C.χ.supp, fun x hx => (C.χ.near x hx).mono fun y hy => congrArg Neg.neg hy⟩, C.c, C.smooth_c, C.near_c, fun y => by rw [neg_mul_neg]; exact C.sq y,
    fun y hy => C.off y (e ▸ hy), C.at_x, fun p hp => C.ge p (e ▸ hp)⟩, by change -C.χ.χ Φ.x = 1; rw [h1, neg_neg], e⟩

/-- The values of `e u` for large `s`. -/
theorem EndTriple.sev_e (T : EndTriple Φ C hB hℓ m hδ) (hx : Φ.x ∈ W.pts) (h1 : C.χ.χ Φ.x = 1) : ∃ s₁ : ℝ, ∀ (u : Mdl.Sp V (ℓ + m + 1) hδ) (p : ℝ × ℝ), s₁ ≤ p.1 →
    sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar Φ.φ p) (T.e u) = Φ.Λ (X.polar Φ.φ p) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) u p) := by
  obtain ⟨s, hs⟩ := Φ.exists_ge (C.χ.near _ hx)
  refine ⟨s, fun u p hp => ?_⟩
  obtain ⟨a1, a2, -⟩ := hs p hp
  have a3 : C.χ.χ (X.polar Φ.φ p) = 1 := Eq.trans a2 h1
  rw [T.e_apply, push, a3, one_smul, NodedSurface.polar, Φ.φ.right_inv a1, Mdl.pval_expPolar]

/-- The values of `r' ξ` for large `s`. -/
theorem EndRes.val_q (T : EndRes Φ C hℓ m hδ) (hx : Φ.x ∈ W.pts) (h1 : C.χ.χ Φ.x = 1) : ∃ s₁ : ℝ, ∀ (ξ : (B.sp ℓ hℓ) m) (p : ℝ × ℝ), s₁ ≤ p.1 →
    Mdl.val (show 2 ≤ ℓ + m by omega) (T.q ξ) p = (2 : ℝ) • Φ.Λ' (X.polar Φ.φ p) (B.ev hℓ m (X.polar Φ.φ p) ξ (X.ds Φ.φ (X.polar Φ.φ p))) := by
  obtain ⟨s, hs⟩ := Φ.exists_ge (C.χ.near _ hx)
  refine ⟨s, fun ξ p hp => ?_⟩
  obtain ⟨a1, a2, -⟩ := hs p hp
  have a3 : C.χ.χ (X.polar Φ.φ p) = 1 := Eq.trans a2 h1
  rw [T.q_apply, Frame.rd, if_pos a1, a3, mul_one]

/-- `r' ξ` vanishes where `ξ(∂_s)` does and for `s ≤ 2`. -/
theorem EndRes.val_q_zero (T : EndRes Φ C hℓ m hδ) {ξ : (B.sp ℓ hℓ) m} {p : ℝ × ℝ} (h : 0 < p.1 → B.ev hℓ m (X.polar Φ.φ p) ξ (X.ds Φ.φ (X.polar Φ.φ p)) = 0) :
    Mdl.val (show 2 ≤ ℓ + m by omega) (T.q ξ) p = 0 := by
  rw [T.q_apply, Frame.rd]
  split_ifs with h2
  · by_cases h3 : X.polar Φ.φ p ∈ tsupport C.χ.χ
    · rw [h (by linarith [C.ge p ⟨h2, h3⟩]), map_zero, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h3, mul_zero, zero_smul]
  · rfl

end One

/-! ## 3. The limits of the coefficients -/

/-- **`L Λ → G` implies `G⁻¹ L Λ → 1` and `Λ' L' G → 1`**, where `H` is the inverse of `G` and `Λ' (L' L) Λ = 1`. All coefficients are bounded with their derivatives. -/
theorem frame_lim {F V T : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup T] [NormedSpace ℝ T] {Λ : ℝ × ℝ → V →L[ℝ] F} {Λ' : ℝ × ℝ → F →L[ℝ] V} {L : ℝ × ℝ → F →L[ℝ] T} {L' : ℝ × ℝ → T →L[ℝ] F}
    {G : ℝ → V →L[ℝ] T} {H : ℝ → T →L[ℝ] V} (h1 : BddEnd Λ) (h2 : BddEnd Λ') (h3 : BddEnd L) (h4 : BddEnd L') (h5 : BddEnd fun p : ℝ × ℝ => G p.2) (h6 : BddEnd fun p : ℝ × ℝ => H p.2) (hGH : ∀ t v, H t (G t v) = v)
    (hL : ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ∀ v, Λ' p (L' p (L p (Λ p v))) = v) (hu : UL (fun p => L p ∘L Λ p) G) :
    (BddEnd (fun p : ℝ × ℝ => H p.2 ∘L (L p ∘L Λ p)) ∧ UL (fun p : ℝ × ℝ => H p.2 ∘L (L p ∘L Λ p)) fun _ => ContinuousLinearMap.id ℝ V) ∧
      BddEnd (fun p : ℝ × ℝ => (Λ' p ∘L L' p) ∘L G p.2) ∧ UL (fun p : ℝ × ℝ => (Λ' p ∘L L' p) ∘L G p.2) fun _ => ContinuousLinearMap.id ℝ V := by
  have c1 : BddEnd fun p => L p ∘L Λ p := h3.bilin (ContinuousLinearMap.compL ℝ V F T) h1
  have c2 : BddEnd fun p => Λ' p ∘L L' p := h2.bilin (ContinuousLinearMap.compL ℝ T F V) h4
  refine ⟨⟨h6.bilin (ContinuousLinearMap.compL ℝ V T V) c1, fun ε hε => ?_⟩, c2.bilin (ContinuousLinearMap.compL ℝ V T V) h5, fun ε hε => ?_⟩
  · obtain ⟨M, s₀, hM, hb⟩ := h6.exists_bound
    obtain ⟨s₁, hs⟩ := hu (ε / (M + 1)) (by positivity)
    refine ⟨max s₀ s₁, fun p hp => ?_⟩
    have a1 := hb p ((le_max_left _ _).trans hp)
    have a2 := hs p ((le_max_right _ _).trans hp)
    have e : H p.2 ∘L (L p ∘L Λ p) - ContinuousLinearMap.id ℝ V = H p.2 ∘L (L p ∘L Λ p - G p.2) := ContinuousLinearMap.ext fun v => by
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, map_sub, hGH, ContinuousLinearMap.id_apply]
    rw [e]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at a2
    nlinarith [norm_nonneg (L p ∘L Λ p - G p.2), norm_nonneg (H p.2)]
  · obtain ⟨M, s₀, hM, hb⟩ := c2.exists_bound
    obtain ⟨s₁, hs⟩ := hu (ε / (M + 1)) (by positivity)
    obtain ⟨s₂, hs₂⟩ := hL
    refine ⟨max (max s₀ s₁) s₂, fun p hp => ?_⟩
    have a1 := hb p (((le_max_left _ _).trans (le_max_left _ _)).trans hp)
    have a2 := hs p (((le_max_right _ _).trans (le_max_left _ _)).trans hp)
    have e : (Λ' p ∘L L' p) ∘L G p.2 - ContinuousLinearMap.id ℝ V = -((Λ' p ∘L L' p) ∘L (L p ∘L Λ p - G p.2)) := ContinuousLinearMap.ext fun v => by
      simp only [_root_.sub_apply, _root_.neg_apply, ContinuousLinearMap.comp_apply, map_sub, hs₂ p ((le_max_right _ _).trans hp), ContinuousLinearMap.id_apply]
      abel
    rw [e, norm_neg]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at a2
    nlinarith [norm_nonneg (L p ∘L Λ p - G p.2), norm_nonneg (Λ' p ∘L L' p)]

/-! ## 4. The operator of the model off the middle of the neck -/

/-- **The operator `N` of the model, moved to the middle `R` of the neck, has values which vanish for `|s - R| ≥ 1`** (`|s + R| ≥ 1` in the second half-cylinder). -/
theorem val_loc_nN_off {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {S : SmLoop V} [FiniteDimensional ℝ (kerLoops J₀ S.1)] {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} {β : ℝ → ℝ} (hβ : IsCutoff β)
    (lam : Mdl.Sp V (k + 1) hd →L[ℝ] kerLoops J₀ S.1) (R : ℝ) (u : P (finrank ℝ V) (k + 1) hd) (p : ℝ × ℝ) :
    (1 ≤ |p.1 - R| → Mdl.val hk (loc R (nN (k := k) (hδ := hd) (neckMatrix_cut hβ) (Mdl.bas V) S.2.2 lam) u).1 p = 0) ∧
      (1 ≤ |p.1 + R| → Mdl.val hk (loc R (nN (k := k) (hδ := hd) (neckMatrix_cut hβ) (Mdl.bas V) S.2.2 lam) u).2 p = 0) := by
  have dz : ∀ σ : ℝ, 1 ≤ |σ| → deriv (fun s => Real.log (β s * β s + (1 - β s) * (1 - β s)) / 2) σ = 0 ∧ deriv (fun s => Real.pi / 4 + Real.arctan (1 - 2 * β s)) σ = 0 := fun σ hσ => by
    obtain ⟨d1, d2⟩ := deriv_cut hβ σ
    rw [hβ.deriv_eq_zero_of hσ] at d1 d2
    exact ⟨by rw [d1]; ring, by rw [d2]; ring⟩
  set r := redL (Mdl.bas V) S.2.2 lam (SFT.Orientation.B _ (k + 1) hd R u) with hr
  have z : loc R (nN (k := k) (hδ := hd) (neckMatrix_cut hβ) (Mdl.bas V) S.2.2 lam) u = (SFT.Orientation.B _ k hd R).symm (rotL (neckMatrix_cut hβ) r) := rfl
  rw [z, B_symm_apply, rotL_apply]
  constructor
  · intro h
    obtain ⟨d1, d2⟩ := dz _ h
    refine (val_shN hk R _ p).trans ?_
    change Mdl.valL hk _ (_ + _) = _
    rw [map_add]
    change Mdl.val hk _ _ + Mdl.val hk _ _ = _
    rw [val_cutN, val_cutN, d1, d2, zero_smul, zero_smul, add_zero]
  · intro h
    obtain ⟨d1, d2⟩ := dz _ h
    refine (val_shN hk (-R) _ p).trans ?_
    change Mdl.valL hk _ (_ - _) = _
    rw [map_sub]
    change Mdl.val hk _ _ - Mdl.val hk _ _ = _
    rw [val_cutN, val_cutN, sub_neg_eq_add, d1, d2, zero_smul, zero_smul, sub_zero]

/-- The values of the reflected function. -/
theorem val_reflN {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (reflN _ k hd u) p = Mdl.val hk u (-p) :=
  Mdl.ext_inner fun i => by rw [Mdl.inner_val, Mdl.inner_val, reflN_apply, evC_reflH]

/-! ## 5. One end of the neck -/

section Main

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {δ : ℕ → ℝ} {𝓔 : PairEnds W δ} {ι : Type} [Fintype ι] (𝒯 : NeckTriv B A 𝓔 ι) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The limits of the coefficients at the end `b`. -/
theorem end_lim (b : Bool) {Φ : B.Frame V A} (hx : Φ.x = 𝓔.x b) (hU : Φ.x ∈ Φ.U) {ϑ : ℝ} (hφ : Φ.φ = rotChart ϑ (𝓔.φ b)) {G : ℝ → V →L[ℝ] SFT.Orbit.Tgt ι} {H : ℝ → SFT.Orbit.Tgt ι →L[ℝ] V} (hG : ContDiff ℝ ∞ G) (hG1 : ∀ t, G (t + 1) = G t)
    (hH : ContDiff ℝ ∞ H) (hH1 : ∀ t, H (t + 1) = H t) (hGH : ∀ t v, H t (G t v) = v) (hu : UL (fun p => (𝒯.T b).L (X.polar Φ.φ p) ∘L Φ.Λ (X.polar Φ.φ p)) G) :
    (BddEnd (fun p : ℝ × ℝ => H p.2 ∘L ((𝒯.T b).L (X.polar Φ.φ p) ∘L Φ.Λ (X.polar Φ.φ p))) ∧ UL (fun p : ℝ × ℝ => H p.2 ∘L ((𝒯.T b).L (X.polar Φ.φ p) ∘L Φ.Λ (X.polar Φ.φ p))) fun _ => ContinuousLinearMap.id ℝ V) ∧
      BddEnd (fun p : ℝ × ℝ => (Φ.Λ' (X.polar Φ.φ p) ∘L (𝒯.T b).L' (X.polar Φ.φ p)) ∘L G p.2) ∧ UL (fun p : ℝ × ℝ => (Φ.Λ' (X.polar Φ.φ p) ∘L (𝒯.T b).L' (X.polar Φ.φ p)) ∘L G p.2) fun _ => ContinuousLinearMap.id ℝ V := by
  have hp : Φ.x ∈ W.pts := hx ▸ 𝓔.mem b
  refine frame_lim (Φ.bdd hp) (Φ.bdd' hp) ((𝒯.T b).coeff_L.bdd _ hp _ Φ.hφ) ((𝒯.T b).coeff_L'.bdd _ hp _ Φ.hφ) (bddEnd_loop hG hG1) (bddEnd_loop hH hH1) hGH ?_ hu
  obtain ⟨s, hs⟩ := Φ.exists_ge (Φ.isOpen.mem_nhds hU)
  refine ⟨max s ((𝒯.T b).s₀ + 1), fun p hp v => ?_⟩
  obtain ⟨-, a2, a3⟩ := hs p ((le_max_left _ _).trans hp)
  have a4 := (le_max_right _ _).trans hp
  have e : X.polar Φ.φ p = X.polar (𝓔.φ b) (p.1, p.2 + ϑ) := by rw [hφ, polar_rotChart]
  have h1 := (𝒯.T b).L'_L (p.1, p.2 + ϑ) (by linarith) (Φ.Λ (X.polar Φ.φ p) v)
  rw [← e] at h1
  rw [h1, ← Φ.proj _ a2 a3, Φ.inv _ a2 a3, Φ.inv _ a2 a3]

/-! ## 6. The neck -/

/-- **`‖S N M - N‖ → 0`** if `S`, `M → 1` and `N` is bounded. -/
theorem tendsto_sandwich {Y Z I : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {l : Filter I} {S : I → Z →L[ℝ] Z} {M : I → Y →L[ℝ] Y} {N : I → Y →L[ℝ] Z} {C : ℝ}
    (hS : Tendsto (fun i => ‖S i - ContinuousLinearMap.id ℝ Z‖) l (𝓝 0)) (hM : Tendsto (fun i => ‖M i - ContinuousLinearMap.id ℝ Y‖) l (𝓝 0)) (hN : ∀ᶠ i in l, ‖N i‖ ≤ C) : Tendsto (fun i => ‖S i ∘L N i ∘L M i - N i‖) l (𝓝 0) := by
  have h : Tendsto (fun i => ‖S i - ContinuousLinearMap.id ℝ Z‖ * (C * (‖M i - ContinuousLinearMap.id ℝ Y‖ + 1)) + C * ‖M i - ContinuousLinearMap.id ℝ Y‖) l (𝓝 0) := by
    simpa using (hS.mul ((hM.add_const 1).const_mul C)).add (hM.const_mul C)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hN] with i hi
  have hC : 0 ≤ C := (norm_nonneg _).trans hi
  have e : S i ∘L N i ∘L M i - N i = (S i - ContinuousLinearMap.id ℝ Z) ∘L N i ∘L M i + N i ∘L (M i - ContinuousLinearMap.id ℝ Y) := ContinuousLinearMap.ext fun v => by
    simp only [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub]; abel
  have m1 : ‖M i‖ ≤ ‖M i - ContinuousLinearMap.id ℝ Y‖ + 1 := by
    have := norm_add_le (M i - ContinuousLinearMap.id ℝ Y) (ContinuousLinearMap.id ℝ Y)
    rw [sub_add_cancel] at this
    linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Y)]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hi m1 (norm_nonneg _) hC)) (norm_nonneg _)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))))

theorem norm_prodMap_le_add {Y Z Y' Z' : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] (f : Y →L[ℝ] Y') (g : Z →L[ℝ] Z') :
    ‖f.prodMap g‖ ≤ ‖f‖ + ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (Prod.norm_def _).trans_le (max_le
    ((f.le_opNorm v.1).trans (mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) (norm_fst_le v) (norm_nonneg _) (by positivity)))
    ((g.le_opNorm v.2).trans (mul_le_mul (le_add_of_nonneg_left (norm_nonneg _)) (norm_snd_le v) (norm_nonneg _) (by positivity))))

/-- The operator `(u₁, u₂) ↦ (T₁ u₁, (T₂ u₂~)~)` on the pairs. -/
def pairT (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (T₁ T₂ : Mdl.Sp V k hd →L[ℝ] Mdl.Sp V k hd) : P (finrank ℝ V) k hd →L[ℝ] P (finrank ℝ V) k hd := T₁.prodMap (reflN _ k hd ∘L T₂ ∘L reflN _ k hd)

theorem tendsto_pairT {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {I : Type*} {l : Filter I} {T₁ T₂ : I → Mdl.Sp V k hd →L[ℝ] Mdl.Sp V k hd} (h₁ : Tendsto (fun i => ‖T₁ i - ContinuousLinearMap.id ℝ _‖) l (𝓝 0)) (h₂ : Tendsto (fun i => ‖T₂ i - ContinuousLinearMap.id ℝ _‖) l (𝓝 0)) :
    Tendsto (fun i => ‖pairT k hd (T₁ i) (T₂ i) - ContinuousLinearMap.id ℝ _‖) l (𝓝 0) := by
  set r := reflN (finrank ℝ V) k hd
  have h : Tendsto (fun i => ‖T₁ i - ContinuousLinearMap.id ℝ _‖ + ‖r‖ * (‖T₂ i - ContinuousLinearMap.id ℝ _‖ * ‖r‖)) l (𝓝 0) := by
    simpa using h₁.add ((h₂.mul_const ‖r‖).const_mul ‖r‖)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h
  have e : pairT k hd (T₁ i) (T₂ i) - ContinuousLinearMap.id ℝ _ = (T₁ i - ContinuousLinearMap.id ℝ _).prodMap (r ∘L (T₂ i - ContinuousLinearMap.id ℝ _) ∘L r) := ContinuousLinearMap.ext fun v => by
    refine Prod.ext rfl ?_
    change r (T₂ i (r v.2)) - v.2 = r (T₂ i (r v.2) - r v.2)
    rw [map_sub, reflN_reflN]
  have n0 : ‖r ∘L (T₂ i - ContinuousLinearMap.id ℝ _) ∘L r‖ ≤ ‖r‖ * (‖T₂ i - ContinuousLinearMap.id ℝ _‖ * ‖r‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  rw [e]
  exact (norm_prodMap_le_add _ _).trans (add_le_add le_rfl n0)

/-- **The restriction `r'` for a pair**, `r' ξ = (r'₁ ξ, -(r'₂ ξ)~)`. -/
def EndRes.pairQ {ℓ m : ℕ} {hℓ : 2 ≤ ℓ} {d : ℝ} {hd : 0 ≤ d} {Φ₁ Φ₂ : B.Frame V A} {C₁ : Φ₁.EndCut} {C₂ : Φ₂.EndCut} (Q₁ : EndRes Φ₁ C₁ hℓ m hd) (Q₂ : EndRes Φ₂ C₂ hℓ m hd) : (B.sp ℓ hℓ) m →L[ℝ] P (finrank ℝ V) (ℓ + m) hd :=
  Q₁.q.prod (-(reflN _ _ hd ∘L Q₂.q))

/-- **The frames at the two ends, read in the chart along the orbit, tend to the frame `G`.** -/
structure ReadLim {J₀ : ComplexStr V} (T : PairFrame B A J₀ (𝓔.x true) (𝓔.x false) (𝓔.φ true) (𝓔.φ false)) (F₀ : SFT.Fredholm.Frame V (Option ι)) : Prop where
  right : ∀ t w, F₀.G t (F₀.L t w) = w
  lim₁ : UL (fun p => (𝒯.T true).L (X.polar T.Φ₁.φ p) ∘L T.Φ₁.Λ (X.polar T.Φ₁.φ p)) fun t => (vecE ι : (Option ι → ℝ) →L[ℝ] SFT.Orbit.Tgt ι) ∘L F₀.G t
  lim₂ : UL (fun p => (𝒯.T false).L (X.polar T.Φ₂.φ p) ∘L T.Φ₂.Λ (X.polar T.Φ₂.φ p)) fun t => (vecE ι : (Option ι → ℝ) →L[ℝ] SFT.Orbit.Tgt ι) ∘L F₀.G (-t)

lemma pairEnds_ne : 𝓔.x true ≠ 𝓔.x false := fun h => by
  have key : ∀ b, 𝓔.x b ∈ (𝓔.φ b).symm '' closedBall 0 1 := fun b => by
    refine ⟨0, mem_closedBall_self zero_le_one, ?_⟩
    have h1 := (𝓔.disk b).1
    rw [← h1.2.1, (𝓔.φ b).left_inv h1.1]
  exact Set.disjoint_left.1 𝓔.disj (key true) (h ▸ key false)

variable {𝒯} {κ P' : Type} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P'] {N : NeckData P' (Option ι) κ} {Dx Dy : CRData P' ι} {ℓ m : ℕ} {hℓ : 2 ≤ ℓ} {hB : B.IsMatched} {h0 : 0 < δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} (hβ : IsCutoff β) {τ : ℝ} (hC : IsCRNeck N Dx Dy τ) (hc : IsNeckCoef N Dx) {v₀ : P'} {J₀ : ComplexStr V} (T : PairFrame B A J₀ (𝓔.x true) (𝓔.x false) (𝓔.φ true) (𝓔.φ false)) [FiniteDimensional ℝ (kerLoops J₀ T.S.1)]
  {C₁ : T.Φ₁.EndCut} {C₂ : T.Φ₂.EndCut} (c₁ : C₁.χ.χ T.Φ₁.x = 1) (c₂ : C₂.χ.χ T.Φ₂.x = 1) {d : ℝ} {hd : 0 ≤ d}
  (T₁ : EndTriple T.Φ₁ C₁ hB hℓ m hd) (T₂ : EndTriple T.Φ₂ C₂ hB hℓ m hd) (Q₁ : EndRes T.Φ₁ C₁ hℓ m hd) (Q₂ : EndRes T.Φ₂ C₂ hℓ m hd)
  (M : NeckMaps hB 𝒯 hℓ h0.le hmono) (𝔏 : LoopReading N v₀ J₀ T.S (-T.ϑ₁))

include c₁ c₂ in
/-- **The restriction to the neck of an extension**, for large `s`. -/
theorem sev_pairE : ∃ s₁ : ℝ, ∀ (u : P (finrank ℝ V) (ℓ + m + 1) hd) (p : ℝ × ℝ), s₁ ≤ p.1 →
    sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar T.Φ₁.φ p) (T₁.pairE T₂ u) = T.Φ₁.Λ (X.polar T.Φ₁.φ p) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) u.1 p) ∧
      sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar T.Φ₂.φ p) (T₁.pairE T₂ u) = T.Φ₂.Λ (X.polar T.Φ₂.φ p) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) u.2 (-p)) := by
  have x1 : T.Φ₁.x ∈ W.pts := by rw [T.at₁]; exact 𝓔.mem true
  have x2 : T.Φ₂.x ∈ W.pts := by rw [T.at₂]; exact 𝓔.mem false
  have ne : T.Φ₁.x ≠ T.Φ₂.x := by rw [T.at₁, T.at₂]; exact pairEnds_ne
  obtain ⟨s₁, h₁⟩ := T₁.sev_e x1 c₁
  obtain ⟨s₂, h₂⟩ := T₂.sev_e x2 c₂
  obtain ⟨s₃, h₃⟩ := T.Φ₁.exists_ge ((isClosed_tsupport C₂.χ.χ).isOpen_compl.mem_nhds fun h => ne (T.Φ₂.pt _ (C₂.χ.supp h) x1))
  obtain ⟨s₄, h₄⟩ := T.Φ₂.exists_ge ((isClosed_tsupport C₁.χ.χ).isOpen_compl.mem_nhds fun h => ne (T.Φ₁.pt _ (C₁.χ.supp h) x2).symm)
  refine ⟨max (max s₁ s₂) (max s₃ s₄), fun u p hp => ?_⟩
  simp only [max_le_iff] at hp
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
  rw [T₁.pairE_apply]
  constructor
  · rw [map_add, h₁ _ p p1, T₂.e_off _ (h₃ p p3).2.1, add_zero]
  · rw [map_add, T₁.e_off _ (h₄ p p4).2.1, h₂ _ p p2, zero_add, val_reflN]

set_option maxHeartbeats 1600000 in
include hC hc in
/-- **The equality for one long neck.** If `a_b` reads the restriction of the extension near the middle of the neck in the frame of the model, and `d_b` the value, then the operator in the neck is `d ∘ N ∘ a`, `N` the operator of the model. -/
theorem neck_frame_eq (hL : ReadLim 𝒯 T 𝔏.F) {v : P'} (hk : 2 ≤ ℓ + m) (hk1 : 2 ≤ ℓ + m + 1) (hv1 : v ∈ N.D ∩ N.C) (ha : N.a v ≠ 0) (hX : ∀ a b t, N.Xx.B a b (v, t) = N.Xx.B a b (v₀, t)) (hY : ∀ a b t, N.Yx.B a b (v, t) = N.Yx.B a b (v₀, t)) (hϑ : ∃ n : ℤ, glTwist (N.a v) = T.ϑ₁ + T.ϑ₂ + n)
    {R : ℝ} (hRd : R = glLength (N.a v) / 2) {s₁ s₂ s₃ : ℝ}
    (hs₁ : ∀ (u : P (finrank ℝ V) (ℓ + m + 1) hd) (p : ℝ × ℝ), s₁ ≤ p.1 → sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar T.Φ₁.φ p) (T₁.pairE T₂ u) = T.Φ₁.Λ (X.polar T.Φ₁.φ p) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) u.1 p) ∧
      sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar T.Φ₂.φ p) (T₁.pairE T₂ u) = T.Φ₂.Λ (X.polar T.Φ₂.φ p) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) u.2 (-p)))
    (hs₂ : ∀ ξ (p : ℝ × ℝ), s₂ ≤ p.1 → Mdl.val hk (Q₁.q ξ) p = (2 : ℝ) • T.Φ₁.Λ' (X.polar T.Φ₁.φ p) (B.ev hℓ m (X.polar T.Φ₁.φ p) ξ (X.ds T.Φ₁.φ (X.polar T.Φ₁.φ p))))
    (hs₃ : ∀ ξ (p : ℝ × ℝ), s₃ ≤ p.1 → Mdl.val hk (Q₂.q ξ) p = (2 : ℝ) • T.Φ₂.Λ' (X.polar T.Φ₂.φ p) (B.ev hℓ m (X.polar T.Φ₂.φ p) ξ (X.ds T.Φ₂.φ (X.polar T.Φ₂.φ p))))
    (big : ∀ s : ℝ, |s - R| ≤ 1 → s₁ ≤ s ∧ s₂ ≤ s ∧ s₃ ≤ s ∧ 𝒯.s₀ + 2 ≤ s ∧ 0 < s)
    {a₁ a₂ : Mdl.Sp V (ℓ + m + 1) hd →L[ℝ] Mdl.Sp V (ℓ + m + 1) hd} {d₁ d₂ : Mdl.Sp V (ℓ + m) hd →L[ℝ] Mdl.Sp V (ℓ + m) hd}
    (e1 : ∀ u (p : ℝ × ℝ), |p.1 - R| ≤ 1 → Mdl.val hk1 (a₁ u) p = 𝔏.F.L p.2 ((vecE ι).symm ((𝒯.T true).L (X.polar T.Φ₁.φ p) (T.Φ₁.Λ (X.polar T.Φ₁.φ p) (Mdl.val hk1 u p)))))
    (e2 : ∀ u (p : ℝ × ℝ), |p.1 - R| ≤ 1 → Mdl.val hk1 (a₂ u) p = 𝔏.F.L (-p.2) ((vecE ι).symm ((𝒯.T false).L (X.polar T.Φ₂.φ p) (T.Φ₂.Λ (X.polar T.Φ₂.φ p) (Mdl.val hk1 u p)))))
    (e3 : ∀ u (p : ℝ × ℝ), |p.1 - R| ≤ 1 → Mdl.val hk (d₁ u) p = T.Φ₁.Λ' (X.polar T.Φ₁.φ p) ((𝒯.T true).L' (X.polar T.Φ₁.φ p) (vecE ι (𝔏.F.G p.2 (Mdl.val hk u p)))))
    (e4 : ∀ u (p : ℝ × ℝ), |p.1 - R| ≤ 1 → Mdl.val hk (d₂ u) p = T.Φ₂.Λ' (X.polar T.Φ₂.φ p) ((𝒯.T false).L' (X.polar T.Φ₂.φ p) (vecE ι (𝔏.F.G (-p.2) (Mdl.val hk u p)))))
    (z1 : ∀ u p, Mdl.val hk u p = 0 → Mdl.val hk (d₁ u) p = 0) (z2 : ∀ u p, Mdl.val hk u p = 0 → Mdl.val hk (d₂ u) p = 0) (u : P (finrank ℝ V) (ℓ + m + 1) hd) :
    Q₁.pairQ Q₂ (M.η' m (neckN N Dx Dy hℓ δ h0 hmono hβ v m (M.ρ m (T₁.pairE T₂ u)))) =
      pairT (ℓ + m) hd d₁ d₂ (loc R (nN (k := ℓ + m) (hδ := hd) (neckMatrix_cut hβ) (Mdl.bas V) T.S.2.2 (𝔏.lamF (ℓ + m + 1) hk1 hd)) (pairT (ℓ + m + 1) hd a₁ a₂ u)) := by
  subst hRd
  set R := glLength (N.a v) / 2 with hRd
  set lam := 𝔏.lamF (ℓ + m + 1) hk1 hd
  have ee' : ∀ w, vecE ι ((vecE ι).symm w) = w := (vecE ι).apply_symm_apply
  set u' := pairT (ℓ + m + 1) hd a₁ a₂ u with hu'
  set Z := loc R (nN (k := ℓ + m) (hδ := hd) (neckMatrix_cut hβ) (Mdl.bas V) T.S.2.2 lam) u' with hZ
  set x := M.ρ m (T₁.pairE T₂ u) with hx
  obtain ⟨f, hf, hf1⟩ := M.ρ_spec m (by omega) (T₁.pairE T₂ u)
  obtain ⟨g, hg⟩ := exists_isRep_one hk (neckN N Dx Dy hℓ δ h0 hmono hβ v m x)
  have pol₁ : ∀ p, X.polar T.Φ₁.φ p = X.polar (𝓔.φ true) (p.1, p.2 + T.ϑ₁) := fun p => by rw [T.chart₁, polar_rotChart]
  have pol₂ : ∀ p, X.polar T.Φ₂.φ p = X.polar (𝓔.φ false) (p.1, p.2 + T.ϑ₂) := fun p => by rw [T.chart₂, polar_rotChart]
  -- the values before the operator
  have hu : ∀ b (y : ℝ × ℝ), |y.1 - glLength (N.a v) / 2| < 1 → f b y = frF 𝔏.F (-T.ϑ₁) (-T.ϑ₂) hk1 u' b y := fun b y hy => by
    obtain ⟨g1, -, -, g6, g7⟩ := big y.1 hy.le
    rw [hf1 b y g7, 𝒯.κ_one g6, one_smul]
    cases b
    · set p : ℝ × ℝ := (y.1, y.2 - T.ϑ₂) with hp
      have ep : X.polar T.Φ₂.φ p = X.polar (𝓔.φ false) y := by rw [pol₂]; congr 1; exact Prod.ext rfl (sub_add_cancel _ _)
      rw [← ep, (hs₁ u p g1).2]
      have h3 : Mdl.val hk1 u'.2 (-p) = 𝔏.F.L (-p.2) ((vecE ι).symm ((𝒯.T false).L (X.polar T.Φ₂.φ p) (T.Φ₂.Λ (X.polar T.Φ₂.φ p) (Mdl.val hk1 u.2 (-p))))) := by
        refine (val_reflN hk1 _ (-p)).trans ?_
        rw [neg_neg]
        refine (e2 _ p hy.le).trans ?_
        exact congrArg (fun w => 𝔏.F.L (-p.2) ((vecE ι).symm ((𝒯.T false).L (X.polar T.Φ₂.φ p) (T.Φ₂.Λ (X.polar T.Φ₂.φ p) w)))) (val_reflN hk1 _ p)
      change _ = vecE ι (𝔏.F.G (-(y.2 + -T.ϑ₂)) (Mdl.val hk1 u'.2 (-y.1, -(y.2 + -T.ϑ₂))))
      rw [show ((-y.1, -(y.2 + -T.ϑ₂)) : ℝ × ℝ) = -p from rfl, h3, show -(y.2 + -T.ϑ₂) = -p.2 from rfl, hL.right, ee']
    · set p : ℝ × ℝ := (y.1, y.2 - T.ϑ₁) with hp
      have ep : X.polar T.Φ₁.φ p = X.polar (𝓔.φ true) y := by rw [pol₁]; congr 1; exact Prod.ext rfl (sub_add_cancel _ _)
      rw [← ep, (hs₁ u p g1).1]
      have h3 : Mdl.val hk1 u'.1 p = 𝔏.F.L p.2 ((vecE ι).symm ((𝒯.T true).L (X.polar T.Φ₁.φ p) (T.Φ₁.Λ (X.polar T.Φ₁.φ p) (Mdl.val hk1 u.1 p)))) := e1 _ p hy.le
      change _ = vecE ι (𝔏.F.G (y.2 + -T.ϑ₁) (Mdl.val hk1 u'.1 (y.1, y.2 + -T.ϑ₁)))
      rw [show ((y.1, y.2 + -T.ϑ₁) : ℝ × ℝ) = p from rfl, h3, show y.2 + -T.ϑ₁ = p.2 from rfl, hL.right, ee']
  have hg1 := fun b (y : ℝ × ℝ) (hy : 0 < y.1) => neckN_frame hℓ hβ hC hc hv1 ha 𝔏 hX hY (ϑ₂ := -T.ϑ₂) (by obtain ⟨n, hn⟩ := hϑ; exact ⟨n, by rw [hn]; ring⟩) u' hf hu hg b hy
  obtain ⟨hη, -⟩ := M.η'_spec m hk _ g hg
  have near0 := fun b (y : ℝ × ℝ) (hy : 0 < y.1) (h : 1 ≤ |y.1 - R|) => neckN_near hℓ hβ hC hc hv1 ha hg b hy h
  have src : ∀ b (q : ℝ × ℝ), 0 < q.1 → X.polar (𝓔.φ b) q ∈ (𝓔.φ b).source := fun b q hq => (𝓔.φ b).map_target ((𝓔.disk b).target (by
    rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])))
  have src₁ : ∀ p : ℝ × ℝ, 0 < p.1 → X.ds T.Φ₁.φ (X.polar T.Φ₁.φ p) = X.ds (𝓔.φ true) (X.polar (𝓔.φ true) (p.1, p.2 + T.ϑ₁)) := fun p hp => by
    rw [pol₁, T.chart₁]; exact ds_rotChart (𝓔.disk true).hol _ (src true _ hp)
  have src₂ : ∀ p : ℝ × ℝ, 0 < p.1 → X.ds T.Φ₂.φ (X.polar T.Φ₂.φ p) = X.ds (𝓔.φ false) (X.polar (𝓔.φ false) (p.1, p.2 + T.ϑ₂)) := fun p hp => by
    rw [pol₂, T.chart₂]; exact ds_rotChart (𝓔.disk false).hol _ (src false _ hp)
  set ξ := M.η' m (neckN N Dx Dy hℓ δ h0 hmono hβ v m x) with hξ
  have off : ∀ p : ℝ × ℝ, (1 ≤ |p.1 - R| → Mdl.val hk Z.1 p = 0) ∧ (1 ≤ |p.1 + R| → Mdl.val hk Z.2 p = 0) := val_loc_nN_off hk hβ lam R u'
  refine Prod.ext (Mdl.val_injective hk fun p => ?_) (Mdl.val_injective hk fun p => ?_)
  · change Mdl.val hk (Q₁.q ξ) p = Mdl.val hk (d₁ Z.1) p
    rcases lt_or_ge |p.1 - R| 1 with h | h
    · obtain ⟨-, g2, -, g6, g7⟩ := big p.1 h.le
      rw [hs₂ ξ p g2, src₁ p g7, pol₁, hη true (p.1, p.2 + T.ϑ₁) g7, 𝒯.κ_one g6, hg1 true (p.1, p.2 + T.ϑ₁) g7, e3 _ p h.le, pol₁]
      have h3 : frF 𝔏.F (-T.ϑ₁) (-T.ϑ₂) hk Z true (p.1, p.2 + T.ϑ₁) = vecE ι (𝔏.F.G p.2 (Mdl.val hk Z.1 p)) := by
        change vecE ι (𝔏.F.G (p.2 + T.ϑ₁ + -T.ϑ₁) (Mdl.val hk Z.1 (p.1, p.2 + T.ϑ₁ + -T.ϑ₁))) = _
        rw [add_neg_cancel_right]
      rw [h3, SFT.Filler.sgn, if_pos rfl, one_mul, one_smul, map_smul, map_smul, smul_smul]
      norm_num
    · rw [z1 _ p ((off p).1 h)]
      refine Q₁.val_q_zero fun hp => ?_
      rw [src₁ p hp, pol₁, hη true (p.1, p.2 + T.ϑ₁) hp, near0 true (p.1, p.2 + T.ϑ₁) hp h, map_zero, smul_zero]
  · change Mdl.val hk (-(reflN _ _ hd (Q₂.q ξ))) p = Mdl.val hk (reflN _ _ hd (d₂ (reflN _ _ hd Z.2))) p
    have h0' : Mdl.val hk (-(reflN _ _ hd (Q₂.q ξ))) p = -Mdl.val hk (Q₂.q ξ) (-p) := (map_neg (Mdl.valL hk p) _).trans (congrArg Neg.neg (val_reflN hk _ p))
    rw [h0', val_reflN]
    set q := -p with hq
    have hqp : -q = p := neg_neg p
    rcases lt_or_ge |q.1 - R| 1 with h | h
    · obtain ⟨-, -, g3, g6, g7⟩ := big q.1 h.le
      rw [hs₃ ξ q g3, src₂ q g7, pol₂, hη false (q.1, q.2 + T.ϑ₂) g7, 𝒯.κ_one g6, hg1 false (q.1, q.2 + T.ϑ₂) g7, e4 _ q h.le, pol₂, val_reflN]
      have h3 : frF 𝔏.F (-T.ϑ₁) (-T.ϑ₂) hk Z false (q.1, q.2 + T.ϑ₂) = vecE ι (𝔏.F.G (-q.2) (Mdl.val hk Z.2 (-q))) := by
        change vecE ι (𝔏.F.G (-(q.2 + T.ϑ₂ + -T.ϑ₂)) (Mdl.val hk Z.2 (-q.1, -(q.2 + T.ϑ₂ + -T.ϑ₂)))) = _
        rw [add_neg_cancel_right]; rfl
      rw [h3, SFT.Filler.sgn, if_neg (by simp), mul_one, map_smul, map_smul, map_smul, smul_smul, smul_smul, ← neg_smul]
      norm_num
    · have h' : 1 ≤ |p.1 + R| := by
        rwa [show q.1 - R = -(p.1 + R) by rw [hq]; change -p.1 - R = _; ring, abs_neg] at h
      have z : Mdl.val hk (reflN _ _ hd Z.2) q = 0 := by rw [val_reflN, hqp]; exact (off p).2 h'
      rw [z2 _ q z, neg_eq_zero]
      refine Q₂.val_q_zero fun hp => ?_
      rw [src₂ q hp, pol₂, hη false (q.1, q.2 + T.ϑ₂) hp, near0 false (q.1, q.2 + T.ϑ₂) hp h, map_zero, smul_zero]

set_option maxHeartbeats 1600000 in
/-- The operators `a_b`, `d_b` of `neck_frame_eq`: they tend to `1` in the norm. -/
theorem exists_frame_ops (hL : ReadLim 𝒯 T 𝔏.F) (hk : 2 ≤ ℓ + m) (hk1 : 2 ≤ ℓ + m + 1) (hd : 0 ≤ d) :
    ∃ (a₁ a₂ : ℝ → Mdl.Sp V (ℓ + m + 1) hd →L[ℝ] Mdl.Sp V (ℓ + m + 1) hd) (d₁ d₂ : ℝ → Mdl.Sp V (ℓ + m) hd →L[ℝ] Mdl.Sp V (ℓ + m) hd),
      (Tendsto (fun R => ‖a₁ R - ContinuousLinearMap.id ℝ _‖) atTop (𝓝 0) ∧ Tendsto (fun R => ‖a₂ R - ContinuousLinearMap.id ℝ _‖) atTop (𝓝 0) ∧ Tendsto (fun R => ‖d₁ R - ContinuousLinearMap.id ℝ _‖) atTop (𝓝 0) ∧ Tendsto (fun R => ‖d₂ R - ContinuousLinearMap.id ℝ _‖) atTop (𝓝 0)) ∧
      (∀ᶠ R in atTop, (∀ u (p : ℝ × ℝ), |p.1 - R| ≤ 1 → Mdl.val hk1 (a₁ R u) p = 𝔏.F.L p.2 ((vecE ι).symm ((𝒯.T true).L (X.polar T.Φ₁.φ p) (T.Φ₁.Λ (X.polar T.Φ₁.φ p) (Mdl.val hk1 u p))))) ∧
        (∀ u (p : ℝ × ℝ), |p.1 - R| ≤ 1 → Mdl.val hk1 (a₂ R u) p = 𝔏.F.L (-p.2) ((vecE ι).symm ((𝒯.T false).L (X.polar T.Φ₂.φ p) (T.Φ₂.Λ (X.polar T.Φ₂.φ p) (Mdl.val hk1 u p))))) ∧
        (∀ u (p : ℝ × ℝ), |p.1 - R| ≤ 1 → Mdl.val hk (d₁ R u) p = T.Φ₁.Λ' (X.polar T.Φ₁.φ p) ((𝒯.T true).L' (X.polar T.Φ₁.φ p) (vecE ι (𝔏.F.G p.2 (Mdl.val hk u p))))) ∧
        ∀ u (p : ℝ × ℝ), |p.1 - R| ≤ 1 → Mdl.val hk (d₂ R u) p = T.Φ₂.Λ' (X.polar T.Φ₂.φ p) ((𝒯.T false).L' (X.polar T.Φ₂.φ p) (vecE ι (𝔏.F.G (-p.2) (Mdl.val hk u p))))) ∧
      ∀ R, (∀ u p, Mdl.val hk u p = 0 → Mdl.val hk (d₁ R u) p = 0) ∧ ∀ u p, Mdl.val hk u p = 0 → Mdl.val hk (d₂ R u) p = 0 := by
  let E₀ : (Option ι → ℝ) →L[ℝ] SFT.Orbit.Tgt ι := (vecE ι : (Option ι → ℝ) →L[ℝ] SFT.Orbit.Tgt ι)
  let E₀' : SFT.Orbit.Tgt ι →L[ℝ] (Option ι → ℝ) := ((vecE ι).symm : SFT.Orbit.Tgt ι →L[ℝ] (Option ι → ℝ))
  have ee : ∀ w, E₀' (E₀ w) = w := (vecE ι).symm_apply_apply
  have pn : ∀ {Y : Type} (f : ℝ → Y), (∀ t, f (t + 1) = f t) → ∀ t, f (-(t + 1)) = f (-t) := fun f h t => by rw [← h (-(t + 1))]; congr 1; ring
  obtain ⟨⟨A1, A2⟩, A3, A4⟩ := end_lim 𝒯 true T.at₁ T.nhd₁ T.chart₁ (G := fun t => E₀ ∘L 𝔏.F.G t) (H := fun t => 𝔏.F.L t ∘L E₀') (contDiff_const.clm_comp 𝔏.F.smooth_G) (fun t => by simp only [𝔏.F.per_G]) (𝔏.F.smooth_L.clm_comp contDiff_const) (fun t => by simp only [𝔏.F.per_L])
    (fun t w => by simp only [ContinuousLinearMap.comp_apply, ee, 𝔏.F.left]) hL.lim₁
  obtain ⟨⟨B1, B2⟩, B3, B4⟩ := end_lim 𝒯 false T.at₂ T.nhd₂ T.chart₂ (G := fun t => E₀ ∘L 𝔏.F.G (-t)) (H := fun t => 𝔏.F.L (-t) ∘L E₀') (contDiff_const.clm_comp (𝔏.F.smooth_G.comp contDiff_neg)) (fun t => by simp only [pn _ 𝔏.F.per_G]) ((𝔏.F.smooth_L.comp contDiff_neg).clm_comp contDiff_const)
    (fun t => by simp only [pn _ 𝔏.F.per_L]) (fun t w => by simp only [ContinuousLinearMap.comp_apply, ee, 𝔏.F.left]) hL.lim₂
  obtain ⟨a₁, a11, a12, -⟩ := exists_nearOne A1 A2 hk1 hd
  obtain ⟨a₂, a21, a22, -⟩ := exists_nearOne B1 B2 hk1 hd
  obtain ⟨d₁, d11, d12, d13⟩ := exists_nearOne A3 A4 hk hd
  obtain ⟨d₂, d21, d22, d23⟩ := exists_nearOne B3 B4 hk hd
  refine ⟨a₁, a₂, d₁, d₂, ⟨a11, a21, d11, d21⟩, ?_, fun R => ⟨d13 R, d23 R⟩⟩
  filter_upwards [a12, a22, d12, d22] with R e1 e2 e3 e4
  exact ⟨e1, e2, e3, e4⟩

omit [Fintype ι] in
theorem exists_norm_loc_of_cut {n k k' : ℕ} (hd : 0 ≤ d) (N : P n k hd →L[ℝ] P n k' hd) (h : ∀ y, N (cutM n k hd isEndCut_endCut y) = N y) : ∃ C, ∀ R, 0 ≤ R → ‖loc R N‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := norm_loc_cut_le n k hd isEndCut_endCut k'
  refine ⟨C * ‖N‖, fun R hR => ?_⟩
  have h1 := hC N R hR
  rwa [show N ∘L cutM n k hd isEndCut_endCut = N from ContinuousLinearMap.ext h] at h1

set_option maxHeartbeats 1600000 in
/-- The operator of the model is bounded, uniformly in the length. -/
theorem exists_norm_loc_nN_le (hk1 : 2 ≤ ℓ + m + 1) (hd : 0 ≤ d) :
    ∃ C, ∀ R, 0 ≤ R → ‖loc R (nN (k := ℓ + m) (hδ := hd) (neckMatrix_cut hβ) (Mdl.bas V) T.S.2.2 (𝔏.lamF (ℓ + m + 1) hk1 hd))‖ ≤ C :=
  exists_norm_loc_of_cut hd _ fun y => nN_cutM isEndCut_endCut T.S.2.2 _ (𝔏.isAverage (ℓ + m + 1) hk1 hd) y

set_option maxHeartbeats 1600000 in
include hC hc c₁ c₂ in
/-- **The operator in the neck, read in the frames at the two ends, is near the operator of the model** if the length tends to `∞`. The hypotheses on the family `v_i`: the parameters are admissible, the loops `X_j`, `Y_j` are those at `v₀`, and the rotation of the gluing is the sum of the two rotations of the frames modulo `1`. -/
theorem tendsto_neck_frame (hL : ReadLim 𝒯 T 𝔏.F) {I : Type*} {l : Filter I} {v : I → P'}
    (hv : ∀ᶠ i in l, v i ∈ N.D ∩ N.C ∧ N.a (v i) ≠ 0 ∧ (∀ a b t, N.Xx.B a b (v i, t) = N.Xx.B a b (v₀, t)) ∧ (∀ a b t, N.Yx.B a b (v i, t) = N.Yx.B a b (v₀, t)) ∧ ∃ n : ℤ, glTwist (N.a (v i)) = T.ϑ₁ + T.ϑ₂ + n)
    (hR : Tendsto (fun i => glLength (N.a (v i))) l atTop) :
    Tendsto (fun i => ‖Q₁.pairQ Q₂ ∘L (M.η' m ∘L neckN N Dx Dy hℓ δ h0 hmono hβ (v i) m ∘L M.ρ m) ∘L T₁.pairE T₂ -
      loc (glLength (N.a (v i)) / 2) (nN (k := ℓ + m) (hδ := hd) (neckMatrix_cut hβ) (Mdl.bas V) T.S.2.2 (𝔏.lamF (ℓ + m + 1) (by omega) hd))‖) l (𝓝 0) := by
  have hk : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + m + 1 := by omega
  obtain ⟨a₁, a₂, d₁, d₂, ⟨a11, a21, d11, d21⟩, hev, h0'⟩ := exists_frame_ops T 𝔏 hL hk hk1 hd
  have hR2 : Tendsto (fun i => glLength (N.a (v i)) / 2) l atTop := hR.atTop_div_const two_pos
  obtain ⟨C, hCb⟩ := exists_norm_loc_nN_le hβ T 𝔏 hk1 hd
  have sand := tendsto_sandwich (tendsto_pairT (d11.comp hR2) (d21.comp hR2)) (tendsto_pairT (a11.comp hR2) (a21.comp hR2)) (N := fun i => loc (glLength (N.a (v i)) / 2) (nN (k := ℓ + m) (hδ := hd) (neckMatrix_cut hβ) (Mdl.bas V) T.S.2.2 (𝔏.lamF (ℓ + m + 1) hk1 hd)))
    (C := C) (by filter_upwards [hR2.eventually_ge_atTop 0] with i hi using hCb _ hi)
  obtain ⟨s₁, hs₁⟩ := sev_pairE T c₁ c₂ T₁ T₂
  obtain ⟨s₂, hs₂⟩ := Q₁.val_q (by rw [T.at₁]; exact 𝓔.mem true) c₁
  obtain ⟨s₃, hs₃⟩ := Q₂.val_q (by rw [T.at₂]; exact 𝓔.mem false) c₂
  refine sand.congr' ?_
  filter_upwards [hv, hR2.eventually hev, hR2.eventually_ge_atTop (|s₁| + |s₂| + |s₃| + 𝒯.s₀ + 8)] with i hvi he hRi
  obtain ⟨hv1, ha, hX, hY, hϑ⟩ := hvi
  have big : ∀ s : ℝ, |s - glLength (N.a (v i)) / 2| ≤ 1 → s₁ ≤ s ∧ s₂ ≤ s ∧ s₃ ≤ s ∧ 𝒯.s₀ + 2 ≤ s ∧ 0 < s := fun s hs => by
    have h1 := (abs_le.1 hs).1
    have := 𝒯.one_le
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [le_abs_self s₁, le_abs_self s₂, le_abs_self s₃, abs_nonneg s₁, abs_nonneg s₂, abs_nonneg s₃]
  have hq := neck_frame_eq (h0 := h0) hβ hC hc T T₁ T₂ Q₁ Q₂ M 𝔏 hL hk hk1 hv1 ha hX hY hϑ rfl hs₁ hs₂ hs₃ big he.1 he.2.1 he.2.2.1 he.2.2.2 (h0' _).1 (h0' _).2
  refine congrArg norm (congrArg (· - _) (ContinuousLinearMap.ext fun u => ?_))
  exact (hq u).symm

end Main

end SFT.Orientation
