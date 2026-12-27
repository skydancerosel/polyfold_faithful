import SFT.Building.IndexBundleFrame

/-!
# The index formula for a bundle over a punctured surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, Proposition 1.7.1, before the
asymptotic constants and the variations of the domain are added.

Let `Φ_x` be frames of the bundle `(P, K)` at the punctures `x`, in which `2 (∂̄ + A)(∂_s)` is `∂_s + J_x ∂_t + S_x(t)` up to decaying terms, in the coordinate `z = e^{-2π(s+it)}`. A frame `G` over
the punctured surface is asymptotic, at every puncture `x`, to `Φ_x β_x(t)` with a smooth loop `β_x` of unitary maps.

* `GlobalFrame`: such a frame. **`GlobalFrame.chern`**: the relative first Chern number `c₁ = - Σ_x μ_M(β_x)`, `μ_M` the Maslov index.
* `czE_twist`: `μ(Φ_{S^β - ε}) = μ(Φ_{S - ε}) - 2 μ_M(β)`.
* **`GlobalFrame.hasLoops`**: in the frame `G` the operator has the loops `S_x^{β_x} = β_x⁻¹ (S_x β_x + J_x β_x')`.
* **`GlobalFrame.index_formula`**: `ind (∂̄ + A) = 2n (1 + #N - g_a - #W.D) - n #Γ + Σ_x μ(Φ_{S_x - ε}) + 2 c₁`.
* **`GlobalFrame.chern_eq`**: `c₁` depends only on the frames `Φ_x` at the punctures.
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

namespace SFT

/-- **The number at an end in another unitary frame.** -/
theorem czE_twist {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} (S : SmLoop V) {β : UnitaryLoop J} (h : β.IsSmooth) {ε : ℝ}
    (hS : (S.shift (-ε)).Nd J) : czE J (S.twist h) ε = czE J S ε - 2 * maslov (spLoop β) := by
  have e : (S.twist h).shift (-ε) = (S.shift (-ε)).twist h := Subtype.ext (ContinuousMap.ext fun x => ContinuousLinearMap.ext fun v => by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    change (S.twist h).1 (t : S¹) v - (- -ε) • v = β.inv.U (t : S¹) ((S.1 (t : S¹) (β.U (t : S¹) v) - (- -ε) • β.U (t : S¹) v) + J.J (β.der t v))
    rw [SmLoop.twist_coe, sub_add_eq_add_sub, map_sub, map_smul, β.inv_apply])
  have h1 : ((S.twist h).shift (-ε)).Nd J := by
    rw [e, SmLoop.Nd, SmLoop.spec_twist]; exact hS
  have h2 : ((S.shift (-ε)).twist h).Nd J := e ▸ h1
  obtain ⟨Φ, hΦ⟩ := SmLoop.exists_arc hS
  obtain ⟨Ψ, hΨ⟩ := SmLoop.exists_arc h2
  rw [czE_eq h1, czE_eq hS, SmLoop.cz_congr e h1, SmLoop.cz_eq _ hΨ, SmLoop.cz_eq _ hΦ, SmLoop.cz_twist _ h hΦ hΨ]

end SFT

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}

/-- The complex structure of a bundle with a frame over the punctured surface has limits at the nodal points. -/
theorem SurfFrame.hasNodeLim (𝒢 : SurfFrame F₀ B) : B.HasNodeLim := fun x hx hΓ => by
  obtain ⟨φ, hφ, h1⟩ := 𝒢.lim_G x hx hΓ
  obtain ⟨φ', hφ', h2⟩ := 𝒢.lim_L x hx hΓ
  have hw : ∀ m, 0 ≤ W.w m x := fun m => (W.w_pos m x).le
  have aG : Asy (fun m => W.w m x) (fun p => 𝒢.G (X.polar φ p)) fun _ => 𝒢.G x :=
    ⟨𝒢.G_coeff.bdd x hx φ hφ, .const _, fun k m => P1WiEnd.mono (Nat.le_add_right k 2) (h1 (k + 2) m (by omega))⟩
  have aL : Asy (fun m => W.w m x) (fun p => 𝒢.L (X.polar φ p)) fun _ => 𝒢.L x :=
    ⟨𝒢.L_coeff.bdd x hx φ hφ, .const _, fun k m => P1WiEnd.mono (Nat.le_add_right k 2) (NodedSurface.endClass_change hφ' hφ (h2 (k + 2) m (by omega)))⟩
  have aI : Asy (fun m => W.w m x) (fun _ : ℝ × ℝ => frameMulI F₀) fun _ => frameMulI F₀ := .refl hw (.const _)
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  refine ⟨φ, hφ, 𝒢.G x ∘L (frameMulI F₀ ∘L 𝒢.L x), fun k m _ => ((aG.comp (aI.comp aL)).cls k m).congr (s₁ := s) fun p hp => ?_⟩
  refine congrArg₂ _ (ContinuousLinearMap.ext fun v => ?_) rfl
  have hy := (hs p hp).2
  change 𝒢.G _ (Complex.I • 𝒢.L _ v) = _
  rw [← 𝒢.cplx _ hy, 𝒢.proj _ hy, B.K_P _ hy]

variable (F₀) in
/-- **A frame over the punctured surface which is asymptotic to the frames at the punctures**, up to unitary loops `β_x`: `Φ_x⁻¹ G e_x → β_x(t)`, faster than all weights of the system. -/
structure GlobalFrame (𝓕 : B.PunctureFrames A) extends SurfFrame F₀ B where
  e : ∀ x, 𝓕.V x ≃L[ℝ] F₀
  e_cplx : ∀ x v, e x ((𝓕.Φ x).J₀.J v) = Complex.I • e x v
  β : ∀ x, UnitaryLoop (𝓕.Φ x).J₀
  smooth_β : ∀ x, (β x).IsSmooth
  lim : ∀ (x : W.Γ) k m, P1WiEnd k (W.w m x.1) fun p =>
    (𝓕.Φ x).Λ' (X.polar (𝓕.Φ x).φ p) ∘L (G (X.polar (𝓕.Φ x).φ p) ∘L (e x : 𝓕.V x →L[ℝ] F₀)) - (β x).U (p.2 : S¹)

namespace GlobalFrame

variable {𝓕 : B.PunctureFrames A} (𝒢 : GlobalFrame F₀ 𝓕)

/-- **The first Chern number relative to the frames at the punctures**: `-Σ_x μ_M(β_x)`. -/
def chern [Fintype W.Γ] : ℤ := -∑ x, maslov (spLoop (𝒢.β x))

/-- The coordinates and the constant frames of the trivial bundle. -/
def ends : TrivEnds W F₀ where
  V := 𝓕.V
  φ x := (𝓕.Φ x).φ
  hφ x := 𝓕.at_x x ▸ (𝓕.Φ x).hφ
  J x := (𝓕.Φ x).J₀
  e := 𝒢.e
  cplx := 𝒢.e_cplx

/-- The loops of the operator in the frame `G`. -/
def loops (x : W.Γ) : SmLoop (𝓕.V x) := (𝓕.Φ x).loop.twist (𝒢.smooth_β x)

lemma adm_loops : 𝒢.ends.frames.Adm 𝒢.loops := fun x m μ hμ => by
  have h1 : μ ∈ specSet (SFT.Fredholm.asymOp (𝓕.Φ x).J₀ (𝓕.Φ x).loop.1) := by rw [← SmLoop.spec_twist _ (𝒢.smooth_β x)]; exact hμ
  have h2 := (𝓕.Φ x).gap m μ h1
  rw [𝓕.at_x] at h2; exact h2

/-- **In the frame `G` the operator has the loops `β_x⁻¹ (S_x β_x + J_x β_x')`.** -/
theorem hasLoops : 𝒢.ends.HasLoops (𝒢.pull A) 𝒢.loops := fun x k m => by
  have hx : x.1 ∈ W.pts := Or.inl x.2
  set Φ := 𝓕.Φ x with hΦ
  have hφ : X.IsHolChart Φ.φ x.1 := 𝒢.ends.hφ x
  have hxp : Φ.x ∈ W.pts := by rw [hΦ, 𝓕.at_x]; exact hx
  have hw : ∀ m, 0 ≤ W.w m x.1 := fun m => (W.w_pos m x.1).le
  let e : 𝓕.V x →L[ℝ] F₀ := (𝒢.e x : 𝓕.V x →L[ℝ] F₀)
  let e' : F₀ →L[ℝ] 𝓕.V x := ((𝒢.e x).symm : F₀ →L[ℝ] 𝓕.V x)
  let y : ℝ × ℝ → X.S := X.polar Φ.φ
  let T : ℝ × ℝ → 𝓕.V x →L[ℝ] 𝓕.V x := fun p => Φ.Λ' (y p) ∘L (𝒢.G (y p) ∘L e)
  let T' : ℝ × ℝ → 𝓕.V x →L[ℝ] 𝓕.V x := fun p => e' ∘L (𝒢.L (y p) ∘L Φ.Λ (y p))
  let b : ℝ → 𝓕.V x →L[ℝ] 𝓕.V x := fun t => (𝒢.β x).U (t : S¹)
  let b' : ℝ → 𝓕.V x →L[ℝ] 𝓕.V x := fun t => (𝒢.β x).inv.U (t : S¹)
  have sb : ContDiff ℝ ∞ b := 𝒢.smooth_β x
  have bb : BddEnd fun p : ℝ × ℝ => b p.2 := bddEnd_loop sb fun t => by simp only [b, AddCircle.coe_add_period]
  have bb' : BddEnd fun p : ℝ × ℝ => b' p.2 := bddEnd_loop (𝒢.smooth_β x).inv fun t => by simp only [b', AddCircle.coe_add_period]
  have bT : BddEnd T := (Φ.bdd' hxp).bilin (ContinuousLinearMap.compL ℝ _ _ _) ((𝒢.G_coeff.bdd x.1 hx _ hφ).bilin (ContinuousLinearMap.compL ℝ _ _ _) (.const e))
  have bT' : BddEnd T' := (BddEnd.const e').bilin (ContinuousLinearMap.compL ℝ _ _ _) ((𝒢.L_coeff.bdd x.1 hx _ hφ).bilin (ContinuousLinearMap.compL ℝ _ _ _) (Φ.bdd hxp))
  have aT : Asy (fun m => W.w m x.1) T fun p => b p.2 := ⟨bT, bb, fun k m => 𝒢.lim x k m⟩
  -- near the puncture
  have hU : ∀ᶠ z in 𝓝 x.1, z ∈ Φ.U := Φ.isOpen.mem_nhds (by have := 𝓕.mem x; rwa [𝓕.at_x] at this)
  obtain ⟨s₁, hs₁⟩ := hφ.exists_polar_nhds hU
  obtain ⟨s₂, hs₂⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x.1)
  have ee : ∀ v, e' (e v) = v := fun v => (𝒢.e x).symm_apply_apply v
  have ee' : ∀ v, e (e' v) = v := fun v => (𝒢.e x).apply_symm_apply v
  have GT : ∀ p : ℝ × ℝ, max s₁ s₂ ≤ p.1 → 𝒢.G (y p) ∘L e = Φ.Λ (y p) ∘L T p := fun p hp => ContinuousLinearMap.ext fun v => by
    have h1 := (hs₁ p ((le_max_left _ _).trans hp)).2
    have h2 := (hs₂ p ((le_max_right _ _).trans hp)).2
    exact ((Φ.proj _ h1 h2 _).trans (𝒢.P_G h2 _)).symm
  have TT : ∀ p : ℝ × ℝ, max s₁ s₂ ≤ p.1 → ∀ v, T' p (T p v) = v := fun p hp v => by
    have h2 := (hs₂ p ((le_max_right _ _).trans hp)).2
    have h3 := congrArg (fun R : 𝓕.V x →L[ℝ] F => R v) (GT p hp)
    change e' (𝒢.L (y p) (Φ.Λ (y p) (T p v))) = v
    change 𝒢.G (y p) (e v) = Φ.Λ (y p) (T p v) at h3
    rw [← h3, 𝒢.inv _ h2, ee]
  have aT' : Asy (fun m => W.w m x.1) T' fun p => b' p.2 := ⟨bT', bb', fun k m => by
    have h1 := (bT'.clm (ContinuousLinearMap.compL ℝ (𝓕.V x) (𝓕.V x) (𝓕.V x))).mul_end ((bb'.clm (ContinuousLinearMap.compL ℝ (𝓕.V x) (𝓕.V x) (𝓕.V x)).flip).mul_end (aT.cls k m))
    refine (h1.clm (-ContinuousLinearMap.id ℝ _)).congr (s₁ := max s₁ s₂) fun p hp => ContinuousLinearMap.ext fun v => ?_
    change -(T' p (T p (b' p.2 v) - b p.2 (b' p.2 v))) = T' p v - b' p.2 v
    have h2 : b p.2 (b' p.2 v) = v := (𝒢.β x).apply_inv _ v
    rw [h2, map_sub, TT p hp]; abel⟩
  obtain ⟨d1, d2⟩ := aT.fderiv
  -- the limit
  have r0 : ∀ k m, P1WiEnd k (W.w m x.1) fun p => zoOf B A Φ.φ Φ.Λ Φ.Λ' (y p) - Φ.S (p.2 : S¹) := fun k m => by
    have h := Φ.rest hxp k m
    rwa [show W.w m Φ.x = W.w m x.1 by rw [hΦ, 𝓕.at_x]] at h
  have r1 : P1WiEnd k (W.w m x.1) fun p => T' p ∘L ((zoOf B A Φ.φ Φ.Λ Φ.Λ' (y p) - Φ.S (p.2 : S¹)) ∘L T p) :=
    (bT'.clm (ContinuousLinearMap.compL ℝ (𝓕.V x) (𝓕.V x) (𝓕.V x))).mul_end ((bT.clm (ContinuousLinearMap.compL ℝ (𝓕.V x) (𝓕.V x) (𝓕.V x)).flip).mul_end (r0 k m))
  have aS : Asy (fun m => W.w m x.1) (fun p : ℝ × ℝ => Φ.S (p.2 : S¹)) fun p => Φ.S (p.2 : S¹) :=
    .refl hw (bddEnd_loop Φ.smooth_S fun t => by simp only [AddCircle.coe_add_period])
  have aJ : Asy (fun m => W.w m x.1) (fun _ : ℝ × ℝ => Φ.J₀.J) fun _ => Φ.J₀.J := .refl hw (.const _)
  have r2 := (aT'.comp (((aS.comp aT).add d1).add (aJ.comp d2))).cls k m
  obtain ⟨s₃, hs₃⟩ := 𝒢.pull_ds (A := A) hφ
  obtain ⟨-, s₄, hs₄⟩ := bT.fderiv_end (1, 0)
  refine (r1.add r2).congr (s₁ := max (max s₁ s₂ + 1) (max s₃ s₄)) fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := max_le_iff.1 hp
  obtain ⟨hp3, hp4⟩ := max_le_iff.1 hp2
  have hp0 : max s₁ s₂ ≤ p.1 := by linarith
  have hyU := (hs₁ p ((le_max_left _ _).trans hp0)).2
  obtain ⟨hyt, hyW⟩ := hs₂ p ((le_max_right _ _).trans hp0)
  -- the limit
  have e1 : fderiv ℝ (fun p : ℝ × ℝ => b p.2) p (1, 0) = 0 ∧ fderiv ℝ (fun p : ℝ × ℝ => b p.2) p (0, 1) = (𝒢.β x).der p.2 := by
    have h5 := ((𝒢.smooth_β x).hasDerivAt p.2).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
    have h6 : fderiv ℝ (fun p : ℝ × ℝ => b p.2) p = _ := h5.fderiv
    rw [h6]; constructor <;> simp
  -- the derivatives of `G e = Λ T`
  have hΛd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, 𝓕.V x →L[ℝ] F) Φ.Λ (y p) := (Φ.smooth _ hyU hyW).mdifferentiableAt (by simp)
  have hGd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀ →L[ℝ] F) 𝒢.G (y p) := (𝒢.smooth_G hyW).self_of_nhds.mdifferentiableAt (by simp)
  have q1 : HasFDerivAt (fun q => Φ.Λ (y q)) (fderiv ℝ (fun q => Φ.Λ (y q)) p) p := (NodedSurface.d_polar hφ hyt hΛd).differentiableAt.hasFDerivAt
  have q2 : HasFDerivAt (fun q => 𝒢.G (y q)) (fderiv ℝ (fun q => 𝒢.G (y q)) p) p := (NodedSurface.d_polar hφ hyt hGd).differentiableAt.hasFDerivAt
  have q3 : HasFDerivAt T (fderiv ℝ T p) p := (hs₄ p hp4).hasFDerivAt
  have key : ∀ (c : ℝ × ℝ) v, fderiv ℝ (fun q => 𝒢.G (y q)) p c (e v) = fderiv ℝ (fun q => Φ.Λ (y q)) p c (T p v) + Φ.Λ (y p) (fderiv ℝ T p c v) := fun c v => by
    have h1 := q2.clm_apply (hasFDerivAt_const (e v) p)
    have h2 := q1.clm_apply (q3.clm_apply (hasFDerivAt_const v p))
    have h3 : (fun q => 𝒢.G (y q) (e v)) =ᶠ[𝓝 p] fun q => Φ.Λ (y q) (T q v) := by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show max s₁ s₂ < p.1 by linarith))] with q hq
      exact congrArg (fun R : 𝓕.V x →L[ℝ] F => R v) (GT q (le_of_lt hq))
    have h4 := congrArg (fun R : ℝ × ℝ →L[ℝ] F => R c) (h1.unique (h2.congr_of_eventuallyEq h3))
    simpa [add_comm] using h4
  obtain ⟨g1, g2⟩ := hφ.fderiv_st hyt hΛd
  have hzo : ∀ w, zoOf B A Φ.φ Φ.Λ Φ.Λ' (y p) w = Φ.Λ' (y p) (B.P (y p) (fderiv ℝ (fun q => Φ.Λ (y q)) p (1, 0) w) + B.K (y p) (fderiv ℝ (fun q => Φ.Λ (y q)) p (0, 1) w) +
      (2 : ℝ) • A (y p) (Φ.Λ (y p) w) (X.ds Φ.φ (y p))) := fun w => by rw [g1, g2]; rfl
  have hLΛ : ∀ v, 𝒢.L (y p) (Φ.Λ (y p) (Φ.Λ' (y p) v)) = 𝒢.L (y p) v := fun v => by rw [Φ.proj _ hyU hyW, 𝒢.L_P hyW]
  have hLP : ∀ v, 𝒢.L (y p) (B.P (y p) v) = 𝒢.L (y p) v := fun v => 𝒢.L_P hyW v
  have hKΛ : ∀ v, B.K (y p) (Φ.Λ (y p) v) = Φ.Λ (y p) (Φ.J₀.J v) := fun v => Φ.cplx _ hyU hyW v
  have hpull := hs₃ p hp3
  change _ = zoOf (triv W F₀) (𝒢.pull A) Φ.φ (fun _ => e) (fun _ => e') (y p) - ((𝓕.Φ x).loop.twist (𝒢.smooth_β x)).1 (p.2 : S¹)
  rw [TrivEnds.zoOf_const, ← hpull]
  ext v
  have hGe : 𝒢.G (y p) (e v) = Φ.Λ (y p) (T p v) := congrArg (fun R : 𝓕.V x →L[ℝ] F => R v) (GT p hp0)
  have l1 : ((𝓕.Φ x).loop.twist (𝒢.smooth_β x)).1 (p.2 : S¹) v = b' p.2 (Φ.S (p.2 : S¹) (b p.2 v) + Φ.J₀.J ((𝒢.β x).der p.2 v)) := rfl
  rw [e1.1, e1.2]
  simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.apply_apply, add_zero, l1]
  change _ = e' ((2 : ℝ) • 𝒢.L (y p) (A (y p) (𝒢.G (y p) (e v)) (X.ds Φ.φ (y p)) + (1 / 2 : ℝ) • (B.P (y p) (fderiv ℝ (fun q => 𝒢.G (y q)) p (1, 0) (e v)) +
    B.K (y p) (fderiv ℝ (fun q => 𝒢.G (y q)) p (0, 1) (e v))))) - _
  rw [hGe, key, key, hzo]
  change e' (𝒢.L (y p) (Φ.Λ (y p) _)) + (e' (𝒢.L (y p) (Φ.Λ (y p) _)) - _) = _
  simp only [map_add, map_sub, map_smul, hLΛ, hLP, hKΛ, smul_add, smul_smul]
  norm_num
  abel

include 𝒢 in
/-- The operator has frames at all points of `W`. -/
lemma exists_frames (hB : B.IsMatched) (hA : B.IsZeroOrder A) : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U := fun x hx => by
  by_cases hΓ : x ∈ W.Γ
  · exact ⟨(𝓕.Φ ⟨x, hΓ⟩).U, by have := 𝓕.mem ⟨x, hΓ⟩; rwa [𝓕.at_x] at this, 𝓕.V ⟨x, hΓ⟩, _, _, _, 𝓕.Φ ⟨x, hΓ⟩, rfl⟩
  · obtain ⟨k, ⟨Ψ⟩⟩ := exists_asymForm_node hB 𝒢.hasNodeLim hA hx hΓ
    exact Ψ.hasFrame hA hx

/-- **The index formula for a bundle over a punctured surface.** Let `Φ_x` be frames at the punctures in which `∂̄ + A` has the loops `S_x`, and let `G` be a frame over the punctured surface with
the number `c₁` relative to the `Φ_x`. Then every operator given by `∂̄ + A` on the decaying sections is Fredholm, on every level, and with `n = dim_ℂ F₀` and small `ε > 0`

  `ind (∂̄ + A) = 2n (1 + #N - g_a - #W.D) - n #Γ + Σ_x μ(Φ_{S_x - ε}) + 2 c₁`. -/
theorem index_formula [Nonempty X.S] [Fintype W.Γ] (hB : B.IsMatched) (hA : B.IsZeroOrder A) {ℓ : ℕ} {hℓ : 2 ≤ ℓ} (m : ℕ)
    {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) {ε : ℝ} (hε : 0 < ε) (hε' : ∀ x ∈ W.Γ, ε < W.w (m + 1) x) :
    (D m).IsFredholm ∧ fredholmIndex (D m) =
      2 * finrank ℂ F₀ * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) - finrank ℂ F₀ * W.Γ.ncard + ∑ x, czE (𝓕.Φ x).J₀ (𝓕.Φ x).loop ε + 2 * 𝒢.chern := by
  have hA₀ := 𝒢.isZeroOrder_pull hA
  obtain ⟨D₀, hD₀⟩ := exists_crOp (isMatched_triv W F₀) hA₀ hℓ
  refine ⟨((isScFredholm_cr hB hA hℓ (𝒢.exists_frames hB hA) hD).2 m).1, ?_⟩
  rw [𝒢.index_pull hA hB hD hD₀ m, (TrivEnds.index_formula hA₀ 𝒢.adm_loops 𝒢.hasLoops m hD₀ hε hε').2, chern]
  have h1 : ∀ x : W.Γ, czE (𝒢.ends.J x) (𝒢.loops x) ε = czE (𝓕.Φ x).J₀ (𝓕.Φ x).loop ε - 2 * maslov (spLoop (𝒢.β x)) := fun x =>
    czE_twist _ (𝒢.smooth_β x) (SmLoop.nd_shift.2 fun h => (𝓕.Φ x).gap (m + 1) _ h
      ⟨by rw [𝓕.at_x]; linarith [hε' x.1 x.2], by linarith⟩)
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **The number `c₁` depends only on the frames at the punctures**, not on the frame over the punctured surface. -/
theorem chern_eq [Nonempty X.S] [Fintype W.Γ] (hB : B.IsMatched) (hA : B.IsZeroOrder A) (𝒢 𝒢' : GlobalFrame F₀ 𝓕) : 𝒢.chern = 𝒢'.chern := by
  obtain ⟨D, hD⟩ := exists_crOp hB hA (ℓ := 2) le_rfl
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x : W.Γ, ε < W.w (0 + 1) x := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : W.Γ, ε < W.w (0 + 1) x := Filter.eventually_all.2 fun x => nhdsWithin_le_nhds (gt_mem_nhds (W.w_pos (0 + 1) x))
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  have h1 := (𝒢.index_formula hB hA 0 hD hε fun x hx => hε' ⟨x, hx⟩).2
  have h2 := (𝒢'.index_formula hB hA 0 hD hε fun x hx => hε' ⟨x, hx⟩).2
  linarith

end GlobalFrame

end SFT.EndSystem.EndBundle
