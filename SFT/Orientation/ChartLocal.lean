import SFT.Orientation.CoordSwap
import SFT.Orientation.ChartRoot

/-!
# The exchange at a puncture for two coordinates with the same marker

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the orientation of an operator depends on the asymptotic markers, not on the coordinates); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

* `sameFrame`: the frame in another coordinate with the same marker, with the same asymptotic loop.
* `mkShift`: the map `τ` of `ChartRoot` as a `Shift`.
* **`glue_eq_of_chart`**: if `φ' = h ∘ φ`, `0 < h'(0) < 1`, the exchanges `R_φ` and `R_φ'` act on orientations in the same way.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A A' : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

lemma rotS_zero' (S : SmLoop V) : rotS S 0 = S := by have := rotS_start S 0; rwa [mul_zero] at this

/-! ## 1. The frames -/

/-- **The frame `Φ` in another coordinate with the same marker**, with the same loop. -/
def sameFrame (Φ : B.Frame V A) (hA : B.IsZeroOrder A) (hx : Φ.x ∈ W.pts) (hU : Φ.x ∈ Φ.U) {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : X.IsHolChart ψ Φ.x) (h : Angle Φ.φ ψ 0) : B.Frame V A :=
  (chartFrame Φ hA hx hU hψ h).withEnd A Φ.loop Φ.gap (by have := rest_chart Φ hA hx hU hψ h; rwa [rotS_zero'] at this)

/-- The map `τ` of `exists_root_chart`, for two frames. -/
def mkShift {Φ Φ' : B.Frame V A} (hx : Φ.x ∈ W.pts) (τ : OpenPartialHomeomorph X.S X.S) (h1 : Φ.x ∈ τ.source) (h2 : τ Φ.x = Φ.x) (hs : τ.target ⊆ Φ.U) (hs' : τ.source ⊆ Φ'.U) (h : ∀ y ∈ τ.source, Φ'.φ y = Φ.φ (τ y)) (sm : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ τ τ.source) : Shift Φ Φ' where
  τ := τ
  sub := hs
  sub' := hs'
  φ_eq := h
  pts y hy hW hz := hW (by
    have e : τ y = τ Φ.x := (Φ.pt _ (hs (τ.map_source hy)) hz).trans h2.symm
    rw [τ.injOn hy h1 e]; exact hx)
  smooth := sm

/-- Near `x` the cut-off functions are `c = 0`, `s = 1`. -/
theorem AnglePos.near {Φ : B.Frame V A} {C : Φ.EndCut} (h : AnglePos C) (hx : Φ.x ∈ W.pts) : ∀ᶠ y in 𝓝 Φ.x, C.c y = 0 ∧ C.χ.χ y = 1 := by
  filter_upwards [C.near_c _ hx] with y hy
  have h1 : C.c y = 0 := hy.trans C.at_x
  have h2 := C.sq y
  rw [h1] at h2
  exact ⟨h1, by nlinarith [(h y).2]⟩

/-! ## 2. The exchanges -/

section Main

variable (Φ : B.Frame V A) (hA : B.IsZeroOrder A) (hA' : B.IsZeroOrder A') (hΓ : Φ.x ∈ W.Γ) (hU : Φ.x ∈ Φ.U) (S' : SmLoop V)
  (gap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp Φ.J₀ S'.1), μ ∉ Ioo (-W.w m Φ.x) 0)
  (rest : ∀ k m, P1WiEnd k (W.w m Φ.x) fun p => zoOf B A' Φ.φ Φ.Λ Φ.Λ' (X.polar Φ.φ p) - S'.1 (p.2 : AddCircle (1 : ℝ)))
  (hAA : ∀ x ∈ W.pts, x ≠ Φ.x → DecaysAt W (A' - A) x) {D D' : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
  (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
  (hD' : ∀ m v y, B.ev hℓ m y (D' m v) = B.cr A' (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
  (F₁ : (D m).IsFredholm) (F₃ : (D' m).IsFredholm)

include rest hA' hAA hD hD' in
/-- The exchange of the loops, in any coordinate with the same marker. -/
theorem near_same {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : X.IsHolChart ψ Φ.x) (h : Angle Φ.φ ψ 0) {C : (sameFrame Φ hA (Or.inl hΓ) hU hψ h).EndCut} (M : (sameFrame Φ hA (Or.inl hΓ) hU hψ h).EndMaps C hB hℓ m) :
    Near M.spliceS.equiv M.spliceF.equiv (prodOp ⟨D m, F₁⟩ (capF (capGap_frame m gap) (ℓ + m))) (prodOp ⟨D' m, F₃⟩ (capF (capGap_frame (S := Φ.loop) m Φ.gap) (ℓ + m))) :=
  (spliceCpt_frame (sameFrame Φ hA (Or.inl hΓ) hU hψ h) hA hA' hΓ (show Φ.x ∈ Φ.U ∩ ψ.source from ⟨hU, hψ.1⟩) S' gap
    (by have := rest_chart (Φ.withEnd A' S' gap rest) hA' (Or.inl hΓ) hU hψ h; rwa [rotS_zero'] at this) hAA hD hD' F₁ F₃ M).near

set_option maxHeartbeats 1000000 in
include rest hA' hAA hD hD' in
/-- **The exchanges for two coordinates with the same marker act on orientations in the same way**, if `φ' = h ∘ φ` with `0 < h'(0) < 1`. -/
theorem glue_eq_of_chart {φ' : OpenPartialHomeomorph X.S ℂ} (hφ' : X.IsHolChart φ' Φ.x) (hϑ : Angle Φ.φ φ' 0) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hd : deriv (fun w => φ' (Φ.φ.symm w)) 0 = c)
    {C : Φ.EndCut} (hC : AnglePos C) (M : Φ.EndMaps C hB hℓ m) {C' : (sameFrame Φ hA (Or.inl hΓ) hU hφ' hϑ).EndCut} (hC' : AnglePos C') (M' : (sameFrame Φ hA (Or.inl hΓ) hU hφ' hϑ).EndMaps C' hB hℓ m)
    (n : Near M.spliceS.equiv M.spliceF.equiv (prodOp ⟨D m, F₁⟩ (capF (capGap_frame m gap) (ℓ + m))) (prodOp ⟨D' m, F₃⟩ (capF (capGap_frame (S := Φ.loop) m Φ.gap) (ℓ + m))))
    (n' : Near M'.spliceS.equiv M'.spliceF.equiv (prodOp ⟨D m, F₁⟩ (capF (capGap_frame m gap) (ℓ + m))) (prodOp ⟨D' m, F₃⟩ (capF (capGap_frame (S := Φ.loop) m Φ.gap) (ℓ + m)))) (q) :
    glue n' q = glue n q := by
  have hx : Φ.x ∈ W.pts := Or.inl hΓ
  obtain ⟨ψ, hψ, a, hτ⟩ := exists_root_chart Φ.hφ hφ' hc hc1 hd
  let Ψ := sameFrame Φ hA hx hU hψ a
  let Φ' := sameFrame Φ hA hx hU hφ' hϑ
  have hU₁ : Ψ.x ∈ Ψ.U := ⟨hU, hψ.1⟩
  have hU₂ : Φ'.x ∈ Φ'.U := ⟨hU, hφ'.1⟩
  -- the cut-off functions of `J`
  obtain ⟨K, hK, -⟩ := exists_endCut_sub Φ hU hx isOpen_univ (mem_univ _)
  obtain ⟨K', hK', -⟩ := exists_endCut_sub Ψ hU₁ hx isOpen_univ (mem_univ _)
  have k1 : ∀ᶠ y in 𝓝 Φ.x, K.c y = 0 ∧ K.χ.χ y = 1 := AnglePos.near hK hx
  have k2 : ∀ᶠ y in 𝓝 Φ.x, K'.c y = 0 ∧ K'.χ.χ y = 1 := AnglePos.near (Φ := Ψ) (C := K') hK' hx
  -- the map `τ`
  obtain ⟨τ, t1, t2, t3, t4, t5, t6⟩ := hτ _ (inter_mem (inter_mem k1 k2) (inter_mem (Φ.isOpen.mem_nhds hU) (inter_mem (Ψ.isOpen.mem_nhds hU₁) (Φ'.isOpen.mem_nhds hU₂))))
  let σ : Shift Φ Ψ := mkShift hx τ t1 t2 (fun y hy => (t4 hy).2.1) (fun y hy => (t3 hy).2.2.1) (fun y hy => (t6 y hy).1) t5
  let σ' : Shift Ψ Φ' := σ.next (fun y hy => (t4 hy).2.2.1) (fun y hy => (t3 hy).2.2.2) (fun y hy => (t6 y hy).2)
  obtain ⟨N⟩ := Φ.nonempty_endMaps K hB hℓ m hΓ hU
  obtain ⟨N'⟩ := Ψ.nonempty_endMaps K' hB hℓ m hΓ hU₁
  -- the map `W`
  let w := N.spliceS.equiv.trans N'.spliceS.equiv.symm
  let ω' := N.spliceF.equiv.trans N'.spliceF.equiv.symm
  have p1 : IsPull σ (valS m hB hℓ) (valS m hB hℓ) (valS m hB hℓ) (valS m hB hℓ) w.toLinearEquiv.toLinearMap := σ.isPull (reading_secs Φ) (reading_secs Ψ) ext_secs (fun y hy => (t4 hy).1.1) (fun y hy => (t3 hy).1.2) (isExch_secs N) (isExch_secs_symm N') fun _ => rfl
  have p2 : IsPull σ (valF B m hℓ) (dsF m hℓ Φ) (valF B m hℓ) (dsF m hℓ Ψ) ω'.toLinearEquiv.toLinearMap := σ.isPull (reading_forms Φ) (reading_forms Ψ) ext_forms (fun y hy => (t4 hy).1.1) (fun y hy => (t3 hy).1.2) (isExch_forms N) (isExch_forms_symm N') fun _ => rfl
  have p1' : IsPull σ' (valS m hB hℓ) (valS m hB hℓ) (valS m hB hℓ) (valS m hB hℓ) w.toLinearEquiv.toLinearMap := p1.next_secs _ _ _ rfl rfl
  have p2' : IsPull σ' (valF B m hℓ) (dsF m hℓ Ψ) (valF B m hℓ) (dsF m hℓ Φ') ω'.toLinearEquiv.toLinearMap := p2.next_forms _ _ _ rfl rfl rfl
  -- the cut-off functions of the exchanges
  obtain ⟨C₀, c1, c2⟩ := exists_endCut_sub Φ hU hx τ.open_target (by rw [← t2]; exact τ.map_source t1)
  obtain ⟨D₀, d1, d2⟩ := exists_endCut_sub Ψ hU₁ hx τ.open_target (by change Φ.x ∈ _; rw [← t2]; exact τ.map_source t1)
  let C₁ := σ.cut t1 t2 C₀ c2
  let D₁ := σ'.cut t1 t2 D₀ d2
  obtain ⟨M₀⟩ := Φ.nonempty_endMaps C₀ hB hℓ m hΓ hU
  obtain ⟨M₁⟩ := Ψ.nonempty_endMaps C₁ hB hℓ m hΓ hU₁
  obtain ⟨L₀⟩ := Ψ.nonempty_endMaps D₀ hB hℓ m hΓ hU₁
  obtain ⟨L₁⟩ := Φ'.nonempty_endMaps D₁ hB hℓ m hΓ hU₂
  have s1 : Carries w M₀.spliceS.equiv M₁.spliceS.equiv := fun h v u => p1.square (reading_secs Ψ) ext_secs c2 (σ.cut_supp t1 t2 C₀ c2) (σ.cut_eq t1 t2 C₀ c2) (isExch_secs M₀) (isExch_secs M₁) (b := id) (fun _ _ => rfl) h v u
  have s2 : Carries ω' M₀.spliceF.equiv M₁.spliceF.equiv := fun h v u => p2.square (reading_forms Ψ) ext_forms c2 (σ.cut_supp t1 t2 C₀ c2) (σ.cut_eq t1 t2 C₀ c2) (isExch_forms M₀) (isExch_forms M₁) (b := id) (fun _ _ => rfl) h v u
  have s1' : Carries w L₀.spliceS.equiv L₁.spliceS.equiv := fun h v u => p1'.square (reading_secs Φ') ext_secs d2 (σ'.cut_supp t1 t2 D₀ d2) (σ'.cut_eq t1 t2 D₀ d2) (isExch_secs L₀) (isExch_secs L₁) (b := id) (fun _ _ => rfl) h v u
  have s2' : Carries ω' L₀.spliceF.equiv L₁.spliceF.equiv := fun h v u => p2'.square (reading_forms Φ') ext_forms d2 (σ'.cut_supp t1 t2 D₀ d2) (σ'.cut_eq t1 t2 D₀ d2) (isExch_forms L₀) (isExch_forms L₁) (b := id) (fun _ _ => rfl) h v u
  -- the exchanges are gluing maps
  have g₀ : ∀ (C : Φ.EndCut) (M : Φ.EndMaps C hB hℓ m), Near M.spliceS.equiv M.spliceF.equiv (prodOp ⟨D m, F₁⟩ (capF (capGap_frame m gap) (ℓ + m))) (prodOp ⟨D' m, F₃⟩ (capF (capGap_frame (S := Φ.loop) m Φ.gap) (ℓ + m))) :=
    fun C M => (spliceCpt_frame Φ hA hA' hΓ hU S' gap rest hAA hD hD' F₁ F₃ M).near
  have g₁ : ∀ (C : Ψ.EndCut) (M : Ψ.EndMaps C hB hℓ m), Near M.spliceS.equiv M.spliceF.equiv (prodOp ⟨D m, F₁⟩ (capF (capGap_frame m gap) (ℓ + m))) (prodOp ⟨D' m, F₃⟩ (capF (capGap_frame (S := Φ.loop) m Φ.gap) (ℓ + m))) :=
    fun C M => near_same Φ hA hA' hΓ hU S' gap rest hAA hD hD' F₁ F₃ hψ a M
  have g₂ : ∀ (C : Φ'.EndCut) (M : Φ'.EndMaps C hB hℓ m), Near M.spliceS.equiv M.spliceF.equiv (prodOp ⟨D m, F₁⟩ (capF (capGap_frame m gap) (ℓ + m))) (prodOp ⟨D' m, F₃⟩ (capF (capGap_frame (S := Φ.loop) m Φ.gap) (ℓ + m))) :=
    fun C M => near_same Φ hA hA' hΓ hU S' gap rest hAA hD hD' F₁ F₃ hφ' hϑ M
  -- `W` on the operators with the end `x` as in `D` and as in `D'`
  have hT : Near w ω' (prodOp ⟨D m, F₁⟩ (capF (capGap_frame m gap) (ℓ + m))) (prodOp ⟨D m, F₁⟩ (capF (capGap_frame m gap) (ℓ + m))) := (g₀ K N).trans (g₁ K' N').symm
  have zero : ∀ A₀ : X.S → F →L[ℝ] E2 →L[ℝ] F, ∀ x ∈ W.pts, x ≠ Φ.x → DecaysAt W (A₀ - A₀) x := fun A₀ x hx _ => decaysAt_of_zero (Eventually.of_forall fun y => sub_self _)
  have hS : Near w ω' (prodOp ⟨D' m, F₃⟩ (capF (capGap_frame m gap) (ℓ + m))) (prodOp ⟨D' m, F₃⟩ (capF (capGap_frame m gap) (ℓ + m))) := by
    have e₀ := (spliceCpt_frame (Φ.withEnd A' S' gap rest) hA' hA' hΓ hU S' gap rest (zero A') hD' hD' F₃ F₃ (mapsWith Φ N A' S' gap rest)).near
    have rψ : ∀ k m, P1WiEnd k (W.w m Φ.x) fun p => zoOf B A' ψ Φ.Λ Φ.Λ' (X.polar ψ p) - S'.1 (p.2 : AddCircle (1 : ℝ)) := by
      have := rest_chart (Φ.withEnd A' S' gap rest) hA' hx hU hψ a; rwa [rotS_zero'] at this
    have e₁ := (spliceCpt_frame (Ψ.withEnd A' S' gap rψ) hA' hA' hΓ hU₁ S' gap rψ (zero A') hD' hD' F₃ F₃ (mapsWith Ψ N' A' S' gap rψ)).near
    exact e₀.trans e₁.symm
  have key := glue_eq_of_square (g₀ _ M₀) (g₁ _ M₁) (g₁ _ L₀) (g₂ _ L₁) hT hS s1 s2 s1' s2' (fun q => glue_eq_of_cuts (Φ := Ψ) hΓ hU₁ d1 (σ.cut_pos t1 t2 C₀ c2 c1) L₀ M₁ g₁ q) q
  exact (glue_eq_of_cuts (Φ := Φ') hΓ hU₂ hC' (σ'.cut_pos t1 t2 D₀ d2 d1) M' L₁ g₂ q).trans (key.trans (glue_eq_of_cuts (Φ := Φ) hΓ hU c1 hC M₀ M g₀ q))

end Main

end SFT.Orientation
