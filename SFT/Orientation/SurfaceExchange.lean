import SFT.Orientation.EndExchange
import SFT.Orientation.CapSum

/-!
# The exchange of the ends of an operator on a surface

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the operators of the ends are glued to an operator on a surface with punctures); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

`D = ∂̄ + A` is a Cauchy–Riemann operator on the sections of a bundle over a noded surface with punctures `x ∈ Γ`, with frames at the punctures in which `D` has the form `∂_s + J ∂_t + S_x(t)`.

* `Frame.spliceCpt`: at one puncture the cut-off maps take `D ⊕ C_{S'}` to `D' ⊕ C_S`, up to compact operators, if `D'` has the loop `S'` at `x` in place of `S`.
* `crF`: the operator `∂̄ + A` as a Fredholm operator.
* `Cuts`: cut-off functions and maps at all punctures, with disjoint supports; `exists_cuts`.
* **`surfEx`**: the operators `D_s` with the loops `S_x` for `x ∈ s` and `0` at the other punctures form an `EndExchange`; `surfEx_univ`: for all punctures this is `D`.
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

open EndSystem EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A A' : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ}

/-! ## 1. One puncture -/

section One

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A)

/-- The loop of a frame has a gap. -/
theorem capGap_frame (m : ℕ) {J : ComplexStr V} {S : SmLoop V} {x : X.S} (gap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp J S.1), μ ∉ Ioo (-W.w m x) 0) : CapGap J S (W.w m x) :=
  ⟨W.w_pos m x, W.w (m + 1) x, W.mono x (Nat.lt_succ_self m), (W.lt (m + 1) x).le, gap (m + 1)⟩

/-- The same cut-off functions for another term. -/
def cutWith (C : Φ.EndCut) (A' : X.S → F →L[ℝ] E2 →L[ℝ] F) (S' : SmLoop V) (gap rest) : (Φ.withEnd A' S' gap rest).EndCut := ⟨C.χ, C.c, C.smooth_c, C.near_c, C.sq, C.off, C.at_x, C.ge⟩

/-- The same maps for another term. -/
def mapsWith {C : Φ.EndCut} (M : Φ.EndMaps C hB hℓ m) (A' : X.S → F →L[ℝ] E2 →L[ℝ] F) (S' : SmLoop V) (gap rest) : (Φ.withEnd A' S' gap rest).EndMaps (cutWith Φ C A' S' gap rest) hB hℓ m :=
  ⟨M.cS, M.rS, M.eS, M.kS, M.cF, M.rF, M.eF, M.kF, M.cS_apply, M.rS_apply, M.eS_apply, M.kS_apply, M.cF_apply, M.rF_apply, M.eF_apply, M.kF_apply⟩

/-- **The exchange of the loop at one puncture**, up to compact operators. -/
theorem spliceCpt_frame (hA : B.IsZeroOrder A) (hA' : B.IsZeroOrder A') (hΓ : Φ.x ∈ W.Γ) (hU : Φ.x ∈ Φ.U) (S' : SmLoop V)
    (gap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp Φ.J₀ S'.1), μ ∉ Ioo (-W.w m Φ.x) 0)
    (rest : ∀ k m, P1WiEnd k (W.w m Φ.x) fun p => zoOf B A' Φ.φ Φ.Λ Φ.Λ' (X.polar Φ.φ p) - S'.1 (p.2 : AddCircle (1 : ℝ)))
    (hAA : ∀ x ∈ W.pts, x ≠ Φ.x → DecaysAt W (A' - A) x) {D D' : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (hD' : ∀ m v y, B.ev hℓ m y (D' m v) = B.cr A' (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (F₁ : (D m).IsFredholm) (F₃ : (D' m).IsFredholm) {C : Φ.EndCut} (M : Φ.EndMaps C hB hℓ m) :
    SpliceCpt M.spliceS M.spliceF ⟨D m, F₁⟩ (capF (capGap_frame m gap) (ℓ + m)) ⟨D' m, F₃⟩ (capF (capGap_frame (S := Φ.loop) m Φ.gap) (ℓ + m)) := by
  obtain ⟨hc, L, hL, hL'⟩ := C.isCoef_cc (Or.inl hΓ) hU
  exact ⟨Frame.isCompactOperator_of_raises (Frame.raises_core hA hA' hAA hD hD' M),
    Frame.isCompactOperator_of_raises ((Φ.withEnd A' S' gap rest).raises_extend (m := m) hA' (cutWith Φ C A' S' gap rest) hD' (eS := M.eS) (eF := M.eF) M.eS_apply M.eF_apply),
    Frame.isCompactOperator_restrict hA hΓ hD M,
    Mdl.isCompactOperator_mulCut (J₀ := Φ.J₀) hc (show 2 ≤ ℓ + m by omega) hL hL' Φ.loop S' M.kS_apply M.kF_apply⟩

/-! ## 2. Two punctures -/

variable {Φ} {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {Φ' : B.Frame V' A'} {C : Φ.EndCut} {C' : Φ'.EndCut}

theorem maps_rS_eS (h : Disjoint (tsupport C.χ.χ) (tsupport C'.χ.χ)) (M : Φ.EndMaps C hB hℓ m) (M' : Φ'.EndMaps C' hB hℓ m) (v) : M'.rS (M.eS v) = 0 := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  refine Mdl.val_injective hk fun p => ?_
  rw [M'.rS_apply, Φ'.rd_notMem (C := ∅) (fun y _ => ?_) (fun h => h.2)]
  · exact (map_zero (Mdl.valL hk p)).symm
  · by_cases hy : y ∈ tsupport C'.χ.χ
    · rw [M.eS_apply, Φ.push_off C.χ _ _ (h.notMem_of_mem_right hy), map_zero, smul_zero]
    · rw [C'.chi_zero hy, zero_smul]

theorem maps_rF_eF (h : Disjoint (tsupport C.χ.χ) (tsupport C'.χ.χ)) (M : Φ.EndMaps C hB hℓ m) (M' : Φ'.EndMaps C' hB hℓ m) (v) : M'.rF (M.eF v) = 0 := by
  have hk : 2 ≤ ℓ + m := by omega
  refine Mdl.val_injective hk fun p => ?_
  rw [M'.rF_apply, Φ'.rd_notMem (C := ∅) (fun y _ => ?_) (fun h => h.2)]
  · exact (map_zero (Mdl.valL hk p)).symm
  · by_cases hy : y ∈ tsupport C'.χ.χ
    · rw [M.eF_apply, Φ.pushF_off C.χ _ _ (h.notMem_of_mem_right hy), smul_zero, _root_.zero_apply, map_zero, smul_zero]
    · rw [C'.chi_zero hy, mul_zero, zero_smul]

theorem maps_cS_eS (h : Disjoint (tsupport C.χ.χ) (tsupport C'.χ.χ)) (M : Φ.EndMaps C hB hℓ m) (M' : Φ'.EndMaps C' hB hℓ m) (v) : M'.cS (M.eS v) = M.eS v := sev_inj hB fun y => by
  rw [M'.cS_apply]
  by_cases hy : y ∈ tsupport C.χ.χ
  · rw [C'.off y (h.notMem_of_mem_left hy), one_smul]
  · rw [M.eS_apply, Φ.push_off C.χ _ _ hy, smul_zero]

theorem maps_cF_eF (h : Disjoint (tsupport C.χ.χ) (tsupport C'.χ.χ)) (M : Φ.EndMaps C hB hℓ m) (M' : Φ'.EndMaps C' hB hℓ m) (v) : M'.cF (M.eF v) = M.eF v := B.ev_inj fun y => by
  rw [M'.cF_apply]
  by_cases hy : y ∈ tsupport C.χ.χ
  · rw [C'.off y (h.notMem_of_mem_left hy), one_smul]
  · rw [M.eF_apply, Φ.pushF_off C.χ _ _ hy, smul_zero, smul_zero]

theorem maps_rS_cS (h : Disjoint (tsupport C.χ.χ) (tsupport C'.χ.χ)) (M : Φ.EndMaps C hB hℓ m) (M' : Φ'.EndMaps C' hB hℓ m) (v) : M'.rS (M.cS v) = M'.rS v := by
  refine Mdl.val_injective (show 2 ≤ ℓ + m + 1 by omega) fun p => ?_
  rw [M'.rS_apply, M'.rS_apply]
  refine congrArg (fun g => Frame.rd Φ'.φ g p) (funext fun y => ?_)
  by_cases hy : y ∈ tsupport C'.χ.χ
  · rw [M.cS_apply, C.off y (h.notMem_of_mem_right hy), one_smul]
  · rw [C'.chi_zero hy, zero_smul, zero_smul]

theorem maps_rF_cF (h : Disjoint (tsupport C.χ.χ) (tsupport C'.χ.χ)) (M : Φ.EndMaps C hB hℓ m) (M' : Φ'.EndMaps C' hB hℓ m) (v) : M'.rF (M.cF v) = M'.rF v := by
  refine Mdl.val_injective (show 2 ≤ ℓ + m by omega) fun p => ?_
  rw [M'.rF_apply, M'.rF_apply]
  refine congrArg (fun g => Frame.rd Φ'.φ g p) (funext fun y => ?_)
  by_cases hy : y ∈ tsupport C'.χ.χ
  · rw [M.cF_apply, C.off y (h.notMem_of_mem_right hy), one_smul]
  · rw [C'.chi_zero hy, mul_zero, zero_smul, zero_smul]

theorem maps_cS_cS (M : Φ.EndMaps C hB hℓ m) (M' : Φ'.EndMaps C' hB hℓ m) (v) : M'.cS (M.cS v) = M.cS (M'.cS v) := sev_inj hB fun y => by
  rw [M'.cS_apply, M.cS_apply, M.cS_apply, M'.cS_apply, smul_comm]

theorem maps_cF_cF (M : Φ.EndMaps C hB hℓ m) (M' : Φ'.EndMaps C' hB hℓ m) (v) : M'.cF (M.cF v) = M.cF (M'.cF v) := B.ev_inj fun y => by
  rw [M'.cF_apply, M.cF_apply, M.cF_apply, M'.cF_apply, smul_comm]

/-- **The cut-off maps of different punctures commute**, if the supports are disjoint. -/
theorem spliceComm_S (h : Disjoint (tsupport C.χ.χ) (tsupport C'.χ.χ)) (M : Φ.EndMaps C hB hℓ m) (M' : Φ'.EndMaps C' hB hℓ m) : SpliceComm M.spliceS M'.spliceS M'.spliceS M.spliceS where
  c_c := maps_cS_cS M M'
  c_p := maps_cS_eS h M M'
  c_q v := (maps_cS_eS h.symm M' M v).symm
  p_x v := (maps_rS_cS h.symm M' M v).symm
  p_p _ := rfl
  p_q := maps_rS_eS h.symm M' M
  q_x := maps_rS_cS h M M'
  q_p := maps_rS_eS h M M'
  q_q _ := rfl

theorem spliceComm_F (h : Disjoint (tsupport C.χ.χ) (tsupport C'.χ.χ)) (M : Φ.EndMaps C hB hℓ m) (M' : Φ'.EndMaps C' hB hℓ m) : SpliceComm M.spliceF M'.spliceF M'.spliceF M.spliceF where
  c_c := maps_cF_cF M M'
  c_p := maps_cF_eF h M M'
  c_q v := (maps_cF_eF h.symm M' M v).symm
  p_x v := (maps_rF_cF h.symm M' M v).symm
  p_p _ := rfl
  p_q := maps_rF_eF h.symm M' M
  q_x := maps_rF_cF h M M'
  q_p := maps_rF_eF h M M'
  q_q _ := rfl

end One

/-! ## 3. All punctures -/

variable (hB hℓ m) in
/-- **The operator `∂̄ + A`** on the level `m`, as a Fredholm operator. -/
def crF (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) : FredholmOp ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B.sp ℓ hℓ) m) :=
  ⟨(exists_crOp hB hA hℓ).choose m, ((isScFredholm_cr hB hA hℓ hE (exists_crOp hB hA hℓ).choose_spec).2 m).1⟩

theorem crF_apply (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (v y) :
    B.ev hℓ m y ((crF m hB hℓ hA hE).1 v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y := (exists_crOp hB hA hℓ).choose_spec m v y

/-- The operator is determined by its values. -/
theorem eq_crF (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) {T : FredholmOp ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B.sp ℓ hℓ) m)}
    (h : ∀ v y, B.ev hℓ m y (T.1 v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) : T = crF m hB hℓ hA hE :=
  Subtype.ext (ContinuousLinearMap.ext fun v => B.ev_inj fun y => by rw [h, crF_apply])

/-- **Cut-off functions and maps at all punctures.** `χ x` is used for the change of the term, `C x` for the maps; the supports of the latter are disjoint. -/
structure Cuts (𝓕 : B.PunctureFrames A) (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ) where
  χ : ∀ x, W.Cut (𝓕.Φ x).U
  one : ∀ x, (χ x).χ (𝓕.Φ x).x = 1
  C : ∀ x, (𝓕.Φ x).EndCut
  M : ∀ x, (𝓕.Φ x).EndMaps (C x) hB hℓ m
  /-- the angle of the rotation is between `0` and `π/2` -/
  pos : ∀ x y, 0 ≤ (C x).c y ∧ 0 ≤ (C x).χ.χ y
  disj : ∀ x y, x ≠ y → Disjoint (tsupport (C x).χ.χ) (tsupport (C y).χ.χ)

/-- **The cut-off functions can be chosen non-negative**, with a smaller support. -/
theorem exists_endCut_pos {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Φ : B.Frame V A} (C : Φ.EndCut) : ∃ C' : Φ.EndCut, (∀ y, 0 ≤ C'.c y ∧ 0 ≤ C'.χ.χ y) ∧ tsupport C'.χ.χ ⊆ tsupport C.χ.χ := by
  let θ : ℝ → ℝ := fun r => Real.pi / 2 * Real.smoothTransition (r * r)
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.mul contDiff_id))
  have b1 : ∀ r, 0 ≤ θ r := fun r => mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  have b2 : ∀ r, θ r ≤ Real.pi / 2 := fun r => mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)
  have s1 : tsupport (fun y => Real.sin (θ (C.χ.χ y))) ⊆ tsupport C.χ.χ := closure_mono (show support (fun y => Real.sin (θ (C.χ.χ y))) ⊆ support C.χ.χ from fun y hy h => hy (by
    change Real.sin (θ (C.χ.χ y)) = 0
    rw [h]; simp [θ]))
  refine ⟨⟨⟨fun y => Real.sin (θ (C.χ.χ y)), (Real.contDiff_sin.comp hθ).contMDiff.comp C.χ.smooth, s1.trans C.χ.supp, fun x hx => ?_⟩, fun y => Real.cos (θ (C.χ.χ y)), (Real.contDiff_cos.comp hθ).contMDiff.comp C.χ.smooth, fun x hx => ?_,
    fun y => ?_, fun y hy => ?_, ?_, fun p hp => C.ge p ⟨hp.1, s1 hp.2⟩⟩, fun y => ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [b1 (C.χ.χ y), Real.pi_pos], b2 _⟩, Real.sin_nonneg_of_nonneg_of_le_pi (b1 _) (by linarith [b2 (C.χ.χ y), Real.pi_pos])⟩, s1⟩
  · filter_upwards [C.χ.near x hx] with y hy
    rw [hy]
  · filter_upwards [C.χ.near x hx] with y hy
    rw [hy]
  · linarith [Real.cos_sq_add_sin_sq (θ (C.χ.χ y)), _root_.sq (Real.cos (θ (C.χ.χ y))), _root_.sq (Real.sin (θ (C.χ.χ y)))]
  · have h2 : Real.sin (θ (C.χ.χ y)) = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => Real.sin (θ (C.χ.χ y))) hy
    have h5 : θ (C.χ.χ y) = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [b1 (C.χ.χ y), Real.pi_pos]) (by linarith [b2 (C.χ.χ y), Real.pi_pos])).1 h2
    change Real.cos (θ (C.χ.χ y)) = 1
    rw [h5, Real.cos_zero]
  · have h1 : C.χ.χ Φ.x * C.χ.χ Φ.x = 1 := by have := C.sq Φ.x; rwa [C.at_x, mul_zero, zero_add] at this
    change Real.cos (θ (C.χ.χ Φ.x)) = 0
    simp [θ, h1]

/-- Cut-off functions with support in a given neighbourhood of the puncture. -/
theorem exists_endCut_sub {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (hU : Φ.x ∈ Φ.U) (hx : Φ.x ∈ W.pts) {N : Set X.S} (hN : IsOpen N) (hxN : Φ.x ∈ N) :
    ∃ C : Φ.EndCut, (∀ y, 0 ≤ C.c y ∧ 0 ≤ C.χ.χ y) ∧ tsupport C.χ.χ ⊆ N := by
  let Φ' : B.Frame V A := { Φ with
    U := Φ.U ∩ N
    isOpen := Φ.isOpen.inter hN
    sub := inter_subset_left.trans Φ.sub
    pt := fun y hy => Φ.pt y hy.1
    off := Or.inl hx
    smooth := fun y hy => Φ.smooth y hy.1
    smooth' := fun y hy => Φ.smooth' y hy.1
    inv := fun y hy => Φ.inv y hy.1
    proj := fun y hy => Φ.proj y hy.1
    cplx := fun y hy => Φ.cplx y hy.1 }
  obtain ⟨C⟩ := Φ'.exists_endCut ⟨hU, hxN⟩
  obtain ⟨C', h1, h2⟩ := exists_endCut_pos (Φ := Φ) ⟨⟨C.χ.χ, C.χ.smooth, C.χ.supp.trans inter_subset_left, C.χ.near⟩, C.c, C.smooth_c, C.near_c, C.sq, C.off, C.at_x, C.ge⟩
  exact ⟨C', h1, h2.trans (C.χ.supp.trans inter_subset_right)⟩

variable (hB hℓ m) in
/-- **They exist**, with supports in given neighbourhoods `N x` of the punctures. -/
theorem exists_cuts (𝓕 : B.PunctureFrames A) {N : W.Γ → Set X.S} (hN : ∀ x, N x ∈ 𝓝 x.1) : ∃ 𝒞 : Cuts 𝓕 hB hℓ m, ∀ x, tsupport (𝒞.χ x).χ ⊆ N x ∧ tsupport (𝒞.C x).χ.χ ⊆ N x := by
  obtain ⟨O, h1, h2⟩ := W.finite.t2_separation
  have e : ∀ x : W.Γ, (𝓕.Φ x).x ∈ interior (N x) ∩ O x.1 := fun x => by
    rw [𝓕.at_x]; exact ⟨mem_interior_iff_mem_nhds.2 (hN x), (h1 x.1).1⟩
  have o : ∀ x : W.Γ, IsOpen (interior (N x) ∩ O x.1) := fun x => isOpen_interior.inter (h1 x.1).2
  choose C hpos hC using fun x => exists_endCut_sub (𝓕.Φ x) (𝓕.mem x) (Or.inl (𝓕.mem_Γ x)) (o x) (e x)
  have key : ∀ x, ∃ χ : W.Cut (𝓕.Φ x).U, χ.χ (𝓕.Φ x).x = 1 ∧ tsupport χ.χ ⊆ N x := fun x => by
    obtain ⟨χ₀, h1⟩ := W.exists_cut (C := {(𝓕.Φ x).x}) isClosed_singleton ((𝓕.Φ x).isOpen.inter isOpen_interior) (singleton_subset_iff.2 ⟨𝓕.mem x, (e x).1⟩)
    exact ⟨⟨χ₀.χ, χ₀.smooth, χ₀.supp.trans inter_subset_left, χ₀.near⟩, h1 _ rfl, fun y hy => interior_subset (χ₀.supp hy).2⟩
  choose χ g1 g2 using key
  refine ⟨⟨χ, g1, C, fun x => ((𝓕.Φ x).nonempty_endMaps (C x) hB hℓ m (𝓕.mem_Γ x) (𝓕.mem x)).some, hpos, fun x y hxy => ?_⟩, fun x => ⟨g2 x, (hC x).trans (inter_subset_left.trans interior_subset)⟩⟩
  exact (h2 x.2 y.2 fun h => hxy (Subtype.ext h)).mono ((hC x).trans inter_subset_right) ((hC y).trans inter_subset_right)

section Ex

variable [DecidableEq W.Γ] [Fintype W.Γ] {𝓕 : B.PunctureFrames A}

/-- The term with the loops `S_x`, `x ∈ s`, and `0` at the other punctures. -/
def Cuts.term (𝒞 : Cuts 𝓕 hB hℓ m) (s : Finset W.Γ) : X.S → F →L[ℝ] E2 →L[ℝ] F := 𝓕.term 𝒞.χ (fun x => Mdl.zeroLoop (𝓕.V x)) sᶜ

theorem Cuts.term_univ (𝒞 : Cuts 𝓕 hB hℓ m) : 𝒞.term Finset.univ = A := by rw [Cuts.term, Finset.compl_univ, PunctureFrames.term, Finset.sum_empty, add_zero]

theorem Cuts.isZeroOrder (𝒞 : Cuts 𝓕 hB hℓ m) (hA : B.IsZeroOrder A) (s : Finset W.Γ) : B.IsZeroOrder (𝒞.term s) := 𝓕.isZeroOrder_term 𝒞.χ _ hA _

theorem Cuts.hasFrame (𝒞 : Cuts 𝓕 hB hℓ m) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (s : Finset W.Γ) : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B (𝒞.term s) U :=
  𝓕.hasFrame_term 𝒞.χ _ 𝒞.one 𝓕.adm_zero hE _

/-- **The exchange at `x` with any cut-off functions** `C` at this puncture. -/
theorem Cuts.splice (𝒞 : Cuts 𝓕 hB hℓ m) (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) {s s' : Finset W.Γ} {x : W.Γ} (hx : x ∉ s) (e : insert x s = s') {C : (𝓕.Φ x).EndCut} (M : (𝓕.Φ x).EndMaps C hB hℓ m) :
    SpliceCpt M.spliceS M.spliceF (crF m hB hℓ (𝒞.isZeroOrder hA s) (𝒞.hasFrame hE s)) (capF (capGap_frame (S := (𝓕.Φ x).loop) m (𝓕.Φ x).gap) (ℓ + m)) (crF m hB hℓ (𝒞.isZeroOrder hA s') (𝒞.hasFrame hE s'))
      (capF (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m (𝓕.adm_zero x)) (ℓ + m)) := by
  have h1 : x ∈ sᶜ := Finset.mem_compl.2 hx
  have h2 : x ∉ s'ᶜ := fun h => Finset.mem_compl.1 h (e ▸ Finset.mem_insert_self x s)
  have h3 : insert x s'ᶜ = sᶜ := by rw [← e, Finset.compl_insert, Finset.insert_erase h1]
  let Φ₀ := (𝓕.Φ x).withEnd (𝒞.term s) (Mdl.zeroLoop (𝓕.V x)) (𝓕.adm_zero x) (𝓕.rest_term_mem 𝒞.χ _ 𝒞.one h1)
  have key := spliceCpt_frame (m := m) Φ₀ (𝒞.isZeroOrder hA s) (𝒞.isZeroOrder hA s') (𝓕.mem_Γ x) (𝓕.mem x) (𝓕.Φ x).loop (𝓕.Φ x).gap (𝓕.rest_term_notMem 𝒞.χ _ h2)
    (fun y hy hyx => decaysAt_of_zero (by
      filter_upwards [𝓕.exTerm_near 𝒞.χ (fun x => Mdl.zeroLoop (𝓕.V x)) (x := x) hy fun h => hyx (h.trans (𝓕.at_x x).symm)] with z hz
      rw [Cuts.term, Cuts.term, ← h3, 𝓕.term_insert 𝒞.χ _ h2, Pi.sub_apply, Pi.add_apply, hz, add_zero, sub_self]))
    (exists_crOp hB (𝒞.isZeroOrder hA s) hℓ).choose_spec (exists_crOp hB (𝒞.isZeroOrder hA s') hℓ).choose_spec (crF m hB hℓ (𝒞.isZeroOrder hA s) (𝒞.hasFrame hE s)).2 (crF m hB hℓ (𝒞.isZeroOrder hA s') (𝒞.hasFrame hE s')).2
    (mapsWith (𝓕.Φ x) M _ _ _ _)
  exact key

/-- **The operators with the loops `S_x`, `x ∈ s`, as an `EndExchange`.** -/
def surfEx (𝒞 : Cuts 𝓕 hB hℓ m) (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) :
    EndExchange W.Γ ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B.sp ℓ hℓ) m) (fun x => Mdl.Sp (𝓕.V x) (ℓ + m + 1) (W.w_pos m (𝓕.Φ x).x).le) fun x => Mdl.Sp (𝓕.V x) (ℓ + m) (W.w_pos m (𝓕.Φ x).x).le where
  T s := crF m hB hℓ (𝒞.isZeroOrder hA s) (𝒞.hasFrame hE s)
  U x := capF (capGap_frame (S := (𝓕.Φ x).loop) m (𝓕.Φ x).gap) (ℓ + m)
  Z x := capF (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m (𝓕.adm_zero x)) (ℓ + m)
  A x := (𝒞.M x).spliceS
  A' x := (𝒞.M x).spliceF
  cpt s s' x hx e := 𝒞.splice hA hE hx e (𝒞.M x)
  comm x y h := spliceComm_S (𝒞.disj x y h) _ _
  comm' x y h := spliceComm_F (𝒞.disj x y h) _ _
  even x := even_par_zero (by omega) _

/-- **For all punctures this is the operator `D`.** -/
theorem surfEx_univ (𝒞 : Cuts 𝓕 hB hℓ m) (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) : (surfEx 𝒞 hA hE).T Finset.univ = crF m hB hℓ hA hE := by
  refine eq_crF hA hE fun v y => (crF_apply (𝒞.isZeroOrder hA _) (𝒞.hasFrame hE _) v y).trans ?_
  rw [𝒞.term_univ]

end Ex

end SFT.Orientation
