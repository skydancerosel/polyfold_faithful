import SFT.Orientation.CutChange

/-!
# Bundle isomorphisms which are constant near a puncture

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15 (the frames at the punctures).

An isomorphism `G` of two bundles tends, in the frames at a puncture, to a constant `γ`. It is deformed to an isomorphism which is equal to `γ` near the puncture and is not changed away from it.

* `exists_smooth_inverse`: the inversion of linear maps near `γ`, extended to a smooth map.
* `BunMap.atEnd`: a map between the bundles with support at one puncture, given in the frames.
* `glue_eq_of_linear`: the paths of isomorphisms `A + t D`, `Γ + t D'` act on orientations in a constant way.
* **`BunMap.exists_flat`**: the deformed isomorphism, and the equality of the two maps on the orientations of the operators.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff unitInterval
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

namespace SFT.Orientation

/-! ## 1. Inversion -/

/-- **The inversion near `γ`**, extended to a smooth map. -/
theorem exists_smooth_inverse {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] (γ : V ≃L[ℝ] V') :
    ∃ ι : (V →L[ℝ] V') → V' →L[ℝ] V, ContDiff ℝ ∞ ι ∧ ∃ ε > 0, ∀ M : V →L[ℝ] V', ‖M - (γ : V →L[ℝ] V')‖ < ε → (∀ v, ι M (M v) = v) ∧ ∀ v, M (ι M v) = v := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨r, hr, h1⟩ := Metric.mem_nhds_iff.1 (ContinuousLinearEquiv.nhds γ)
  let b : ContDiffBump (γ : V →L[ℝ] V') := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun M => b M • ContinuousLinearMap.inverse M, contDiff_iff_contDiffAt.2 fun M => ?_, r / 4, by positivity, fun M hM => ?_⟩
  · by_cases hM : M ∈ ball (γ : V →L[ℝ] V') r
    · obtain ⟨e, rfl⟩ := h1 hM
      exact b.contDiff.contDiffAt.smul (contDiffAt_map_inverse e)
    · have h2 : M ∉ tsupport b := by
        rw [b.tsupport_eq]
        intro h
        exact hM (closedBall_subset_ball (show r / 2 < r by linarith) h)
      refine (contDiffAt_const (c := (0 : V' →L[ℝ] V))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds h2] with N hN
      rw [image_eq_zero_of_notMem_tsupport hN, zero_smul]
  · have h2 : M ∈ closedBall (γ : V →L[ℝ] V') (r / 4) := mem_closedBall.2 (by rw [dist_eq_norm]; exact hM.le)
    obtain ⟨e, rfl⟩ := h1 (closedBall_subset_ball (show r / 4 < r by linarith) h2)
    have h3 : b (e : V →L[ℝ] V') = 1 := b.one_of_mem_closedBall h2
    simp only [h3, one_smul, ContinuousLinearMap.inverse_equiv]
    exact ⟨fun v => e.symm_apply_apply v, fun v => e.apply_symm_apply v⟩

/-! ## 2. Linear paths of isomorphisms -/

section Path

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The inverses along a continuous path of isomorphisms are continuous. -/
theorem continuous_symm {T : Type*} [TopologicalSpace T] {A : T → E ≃L[ℝ] G} (h : Continuous fun t => (A t : E →L[ℝ] G)) : Continuous fun t => ((A t).symm : G →L[ℝ] E) := by
  have e : (fun t => ((A t).symm : G →L[ℝ] E)) = fun t => ContinuousLinearMap.inverse (A t : E →L[ℝ] G) := funext fun t => (ContinuousLinearMap.inverse_equiv (A t)).symm
  rw [e]
  exact continuous_iff_continuousAt.2 fun t => ((contDiffAt_map_inverse (n := 0) (A t)).continuousAt).comp (f := fun t => (A t : E →L[ℝ] G)) h.continuousAt

/-- **Linear paths of isomorphisms** act on orientations in a constant way. -/
theorem glue_eq_of_linear {T : FredholmOp E F} {S : FredholmOp G H} (A : I → E ≃L[ℝ] G) (Γ : I → F ≃L[ℝ] H) {A₀ D : E →L[ℝ] G} {Γ₀ D' : F →L[ℝ] H} (hA : ∀ t v, A t v = A₀ v + (t : ℝ) • D v) (hΓ : ∀ t v, Γ t v = Γ₀ v + (t : ℝ) • D' v)
    (h : ∀ t, Near (A t) (Γ t) T S) (r : Or T) : glue (h 0) r = glue (h 1) r := by
  have cA : Continuous fun t => (A t : E →L[ℝ] G) := by
    have e : (fun t => (A t : E →L[ℝ] G)) = fun t : I => A₀ + (t : ℝ) • D := funext fun t => ContinuousLinearMap.ext fun v => hA t v
    rw [e]; fun_prop
  have cΓ : Continuous fun t => (Γ t : F →L[ℝ] H) := by
    have e : (fun t => (Γ t : F →L[ℝ] H)) = fun t : I => Γ₀ + (t : ℝ) • D' := funext fun t => ContinuousLinearMap.ext fun v => hΓ t v
    rw [e]; fun_prop
  exact glue_eq_of_path A Γ cA cΓ (continuous_symm cA) h r

end Path

/-! ## 3. Maps with support at a puncture -/

open EndSystem EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {B : W.EndBundle F} {B' : W.EndBundle F'} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X.S → F' →L[ℝ] E2 →L[ℝ] F'} {ℓ m : ℕ} {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ}
  {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

namespace BunMap

/-- **A map with support at one puncture**, given by `N` in the frames, with the cut-off function `χ`. -/
def atEnd (Φ : B.Frame V A) (Φ' : B'.Frame V' A') (hφ : Φ'.φ = Φ.φ) (hx : Φ'.x = Φ.x) (hΓ : Φ.x ∈ W.Γ) (χ : W.Cut (Φ.U ∩ Φ'.U)) (N : X.S → V →L[ℝ] V')
    (hN : ∀ y ∈ tsupport χ.χ, y ∉ W.pts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] V') ∞ N y) (hb : BddEnd fun p => N (X.polar Φ.φ p)) (hJ : ∀ y ∈ tsupport χ.χ, y ∉ W.pts → ∀ v, N y (Φ.J₀.J v) = Φ'.J₀.J (N y v)) : BunMap B B' := by
  have hW : Φ.x ∈ W.pts := Or.inl hΓ
  have z0 : ∀ y ∉ tsupport χ.χ, χ.χ y • (Φ'.Λ y ∘L (N y ∘L Φ.Λ' y)) = 0 := fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have off : ∀ x ∈ W.pts, x ≠ Φ.x → x ∉ tsupport χ.χ := fun x hx h h' => h (Φ.pt x (χ.supp h').1 hx)
  have near0 : ∀ x ∈ W.pts, x ≠ Φ.x → ∀ᶠ y in 𝓝 x, χ.χ y • (Φ'.Λ y ∘L (N y ∘L Φ.Λ' y)) = 0 := fun x hx h => by
    filter_upwards [(isClosed_tsupport χ.χ).isOpen_compl.mem_nhds (off x hx h)] with y hy using z0 y hy
  refine ⟨fun y => χ.χ y • (Φ'.Λ y ∘L (N y ∘L Φ.Λ' y)), isCoeff_iff_exists.2 ⟨fun y hy => ?_, fun x hx => ?_⟩, fun y hy v => ?_, fun x hx hxΓ => ?_, fun x x' h => ?_⟩
  · by_cases hs : y ∈ tsupport χ.χ
    · exact (χ.smooth y).smul ((Φ'.smooth y (χ.supp hs).2 hy).clm_comp ((hN y hs hy).clm_comp (Φ.smooth' y (χ.supp hs).1 hy)))
    · refine (contMDiffAt_const (c := (0 : F →L[ℝ] F'))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ.χ).isOpen_compl.mem_nhds hs] with z hz using z0 z hz
  · by_cases h : x = Φ.x
    · subst h
      refine ⟨Φ.φ, Φ.hφ, ?_⟩
      obtain ⟨s, hs⟩ := Φ.exists_ge (χ.near _ hx)
      have b1 : BddEnd fun p => Φ'.Λ (X.polar Φ.φ p) := hφ ▸ Φ'.bdd (hx' hx)
      have b2 := (b1.bilin (ContinuousLinearMap.compL ℝ F V' F') (hb.bilin (ContinuousLinearMap.compL ℝ F V V') (Φ.bdd' hx))).clm (χ.χ Φ.x • ContinuousLinearMap.id ℝ (F →L[ℝ] F'))
      refine b2.congr (s₁ := s) fun p hp => ?_
      have h1 : χ.χ (X.polar Φ.φ p) = χ.χ Φ.x := (hs p hp).2.1
      rw [h1]; rfl
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (near0 x hx h)
      exact ⟨φ, hφ, (BddEnd.const (0 : F →L[ℝ] F')).congr (s₁ := s) fun p hp => (hs p hp).2.symm⟩
  · by_cases hs : y ∈ tsupport χ.χ
    · change χ.χ y • Φ'.Λ y (N y (Φ.Λ' y (B.K y v))) = B'.K y (χ.χ y • Φ'.Λ y (N y (Φ.Λ' y v)))
      have h1 : Φ.Λ' y (B.K y v) = Φ.J₀.J (Φ.Λ' y v) := by
        rw [← B.K_P y hy, ← Φ.proj y (χ.supp hs).1 hy, Φ.cplx y (χ.supp hs).1 hy, Φ.inv y (χ.supp hs).1 hy]
      rw [h1, hJ y hs hy, map_smul, Φ'.cplx y (χ.supp hs).2 hy]
    · rw [z0 y hs]; simp
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    have hne : x ≠ Φ.x := fun h => hxΓ (h ▸ hΓ)
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (near0 x hx hne)
    refine ⟨φ, hφ, fun k m _ => (end_zero (W.w_pos m x).le).congr (s₁ := s) fun p hp => ?_⟩
    rw [z0 x (off x hx hne), sub_zero]; exact (hs p hp).2.symm
  · have h1 : ∀ z ∈ W.pts, z ∉ W.Γ → χ.χ z • (Φ'.Λ z ∘L (N z ∘L Φ.Λ' z)) = 0 := fun z hz hzΓ => z0 z (off z hz fun h => hzΓ (h ▸ hΓ))
    have a : ∀ z ∈ s(x, x'), z ∈ W.pts ∧ z ∉ W.Γ := fun z hz => ⟨Or.inr ⟨_, h, hz⟩, W.disj _ h z hz⟩
    obtain ⟨a1, a2⟩ := a x (Sym2.mem_mk_left x x')
    obtain ⟨a3, a4⟩ := a x' (Sym2.mem_mk_right x x')
    rw [h1 x a1 a2, h1 x' a3 a4]
where hx' := fun (h : Φ.x ∈ W.pts) => (hx ▸ h : Φ'.x ∈ W.pts)

lemma atEnd_apply (Φ : B.Frame V A) (Φ' : B'.Frame V' A') (hφ hx hΓ χ N hN hb hJ) (y : X.S) (v : F) : (atEnd Φ Φ' hφ hx hΓ χ N hN hb hJ).G y v = χ.χ y • Φ'.Λ y (N y (Φ.Λ' y v)) := rfl

/-- `g + t δ`. -/
def addSmul (g δ : BunMap B B') (t : ℝ) : BunMap B B' where
  G y := g.G y + t • δ.G y
  coeff := g.coeff.add (δ.coeff.clm (t • ContinuousLinearMap.id ℝ (F →L[ℝ] F')))
  cplx y hy v := by simp only [_root_.add_apply, _root_.smul_apply, g.cplx y hy, δ.cplx y hy, map_add, map_smul]
  lim x hx hΓ := by
    obtain ⟨φ, hφ, h1⟩ := g.lim x hx hΓ
    obtain ⟨φ', hφ', h2⟩ := δ.lim x hx hΓ
    refine ⟨φ, hφ, fun k m hk => ?_⟩
    have h3 : EndClass k (W.w m x) (fun p => δ.G (X.polar φ p)) (δ.G x) := P1WiEnd.mono (Nat.le_add_right k 2) (NodedSurface.endClass_change hφ' hφ (h2 (k + 2) m (Nat.le_add_left 2 k)))
    refine ((h1 k m hk).add (h3.clm (t • ContinuousLinearMap.id ℝ (F →L[ℝ] F')))).congr (s₁ := 0) fun p _ => ?_
    rfl
  pair x y h := by rw [g.pair x y h, δ.pair x y h]

/-! ## 4. The deformation -/

section Flat

variable {g : BunMap B B'} {g' : BunMap B' B}

/-- A neighbourhood of the puncture on which the map in the frames is near `γ`. -/
theorem exists_near (Φ : B.Frame V A) (Φ' : B'.Frame V' A') (hx : Φ'.x = Φ.x) (hU : Φ.x ∈ Φ.U) (hU' : Φ'.x ∈ Φ'.U) (hΓ : Φ.x ∈ W.Γ) {γ : V →L[ℝ] V'}
    (hγ : ∀ k m, P1WiEnd k (W.w m Φ.x) fun p => g.inFrames Φ Φ' (X.polar Φ.φ p) - γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : Set X.S, IsOpen O ∧ Φ.x ∈ O ∧ O ⊆ Φ.U ∩ Φ'.U ∧ ∀ y ∈ O, y ∉ W.pts → ‖g.inFrames Φ Φ' y - γ‖ < ε := by
  have h1 := (tendsto_of_end le_rfl (W.w_pos 0 Φ.x) (hγ 2 0)).eventually (Metric.ball_mem_nhds 0 hε)
  rw [eventually_comap] at h1
  obtain ⟨s, hs⟩ := eventually_atTop.1 h1
  let r := Real.exp (-2 * Real.pi * s)
  refine ⟨(Φ.U ∩ Φ'.U) ∩ (Φ.φ.source ∩ Φ.φ ⁻¹' ball 0 r), (Φ.isOpen.inter Φ'.isOpen).inter (Φ.φ.isOpen_inter_preimage isOpen_ball), ⟨⟨hU, hx ▸ hU'⟩, Φ.sub hU, ?_⟩, inter_subset_left, fun y hy hW => ?_⟩
  · rw [mem_preimage, Φ.hφ.2.1]; exact mem_ball_self (Real.exp_pos _)
  · obtain ⟨p, -, hp, hpy⟩ := Φ.exists_cyl hy.1.1 hW
    have h2 := hy.2.2
    rw [mem_preimage, ← hp, mem_ball_zero_iff, GWMemoir.norm_expPolar, Real.exp_lt_exp] at h2
    have h3 : s ≤ p.1 := by nlinarith [Real.pi_pos]
    have h4 := hs p.1 h3 p rfl
    rw [dist_zero_right, hpy] at h4
    exact h4

variable (g) in
lemma inFrames_J (Φ : B.Frame V A) (Φ' : B'.Frame V' A') {y : X.S} (hU : y ∈ Φ.U) (hU' : y ∈ Φ'.U) (hW : y ∉ W.pts) (v : V) : g.inFrames Φ Φ' y (Φ.J₀.J v) = Φ'.J₀.J (g.inFrames Φ Φ' y v) := by
  change Φ'.Λ' y (g.G y (Φ.Λ y _)) = Φ'.J₀.J (Φ'.Λ' y (g.G y (Φ.Λ y v)))
  rw [← Φ.cplx y hU hW, g.cplx y hW, ← B'.K_P y hW, ← Φ'.proj y hU' hW, Φ'.cplx y hU' hW, Φ'.inv y hU' hW]

variable (g) in
lemma frame_inFrames (Φ : B.Frame V A) (Φ' : B'.Frame V' A') {y : X.S} (hU : y ∈ Φ.U) (hU' : y ∈ Φ'.U) (hW : y ∉ W.pts) (v : V) : Φ'.Λ y (g.inFrames Φ Φ' y v) = g.G y (Φ.Λ y v) := by
  change Φ'.Λ y (Φ'.Λ' y (g.G y (Φ.Λ y v))) = _
  rw [Φ'.proj y hU' hW, ← g.map_P hW, Φ.proj_frame hU hW]

variable (g) in
lemma smooth_inFrames (Φ : B.Frame V A) (Φ' : B'.Frame V' A') {y : X.S} (hU : y ∈ Φ.U) (hU' : y ∈ Φ'.U) (hW : y ∉ W.pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] V') ∞ (g.inFrames Φ Φ') y :=
  (Φ'.smooth' y hU' hW).clm_comp ((g.coeff.smooth y hW).clm_comp (Φ.smooth y hU hW))

variable (g) in
lemma bdd_inFrames (Φ : B.Frame V A) (Φ' : B'.Frame V' A') (hφ : Φ'.φ = Φ.φ) (hx : Φ'.x = Φ.x) (hW : Φ.x ∈ W.pts) : BddEnd fun p => g.inFrames Φ Φ' (X.polar Φ.φ p) := by
  have hW' : Φ'.x ∈ W.pts := hx ▸ hW
  have b2 : BddEnd fun p => Φ'.Λ' (X.polar Φ.φ p) := hφ ▸ Φ'.bdd' hW'
  exact b2.bilin (ContinuousLinearMap.compL ℝ V F' V') ((g.coeff.bdd Φ.x hW Φ.φ Φ.hφ).bilin (ContinuousLinearMap.compL ℝ V F F') (Φ.bdd hW))

set_option maxHeartbeats 800000 in
/-- **Isomorphisms which are equal to `γ` near the puncture.** `G` tends in the frames to `γ`; then there is an isomorphism `Ĝ` which is `γ` in the frames near the puncture, is `G` near the other points of `W`, and acts in the same way on the
orientations of the operators. -/
theorem exists_flat (i : IsInv g g') (i' : IsInv g' g) (Φ : B.Frame V A) (Φ' : B'.Frame V' A') (hφ : Φ'.φ = Φ.φ) (hx : Φ'.x = Φ.x) (hU : Φ.x ∈ Φ.U) (hU' : Φ'.x ∈ Φ'.U) (hΓ : Φ.x ∈ W.Γ) (γ : V ≃L[ℝ] V')
    (hJ : ∀ v, γ (Φ.J₀.J v) = Φ'.J₀.J (γ v)) (hS : ∀ t v, γ (Φ.S t v) = Φ'.S t (γ v)) (hγ : ∀ k m, P1WiEnd k (W.w m Φ.x) fun p => g.inFrames Φ Φ' (X.polar Φ.φ p) - (γ : V →L[ℝ] V'))
    (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (hd : DecaysTo W (g.term A A')) :
    ∃ (q : BunMap B B') (q' : BunMap B' B) (j : IsInv q q') (j' : IsInv q' q) (hd' : DecaysTo W (q.term A A')), (∀ᶠ y in 𝓝 Φ.x, y ∉ W.pts → q.inFrames Φ Φ' y = γ) ∧ (∀ z ∈ W.pts, z ≠ Φ.x → ∀ᶠ y in 𝓝 z, q.G y = g.G y) ∧
      ∀ (hE hE') (r : Or (crF m hB hℓ hA hE)), glue (near_crF (hB' := hB') i i' hA hA' hE hE' hd) r = glue (near_crF (hB' := hB') j j' hA hA' hE hE' hd') r := by
  have hW : Φ.x ∈ W.pts := Or.inl hΓ
  obtain ⟨ι, hι, ε, hε, hinv⟩ := exists_smooth_inverse γ
  obtain ⟨O, hO, hxO, hOU, near⟩ := exists_near (g := g) Φ Φ' hx hU hU' hΓ hγ hε
  obtain ⟨L, hL, h1L, hLO⟩ := exists_compact_between (isCompact_singleton (x := Φ.x)) hO (singleton_subset_iff.2 hxO)
  obtain ⟨κ₀, hκ₀⟩ := W.exists_cut (C := {Φ.x}) isClosed_singleton isOpen_interior h1L
  -- a cut-off function with values in `[0, 1]`
  let κ : W.Cut (Φ.U ∩ Φ'.U) := ⟨fun y => Real.smoothTransition (κ₀.χ y), Real.smoothTransition.contDiff.contMDiff.comp κ₀.smooth, by
      refine (closure_mono (show support (fun y => Real.smoothTransition (κ₀.χ y)) ⊆ support κ₀.χ from fun y hy h => hy ?_)).trans (κ₀.supp.trans (interior_subset.trans (hLO.trans hOU)))
      change Real.smoothTransition (κ₀.χ y) = 0
      rw [h]; exact Real.smoothTransition.zero, fun x hx => by filter_upwards [κ₀.near x hx] with y hy; rw [hy]⟩
  have κ1 : κ.χ Φ.x = 1 := by change Real.smoothTransition (κ₀.χ Φ.x) = 1; rw [hκ₀ _ rfl]; exact Real.smoothTransition.one
  have κL : ∀ y ∉ L, κ.χ y = 0 := fun y hy => by
    change Real.smoothTransition (κ₀.χ y) = 0
    rw [image_eq_zero_of_notMem_tsupport (f := κ₀.χ) fun h => hy (interior_subset (κ₀.supp h))]; exact Real.smoothTransition.zero
  have κI : ∀ y, 0 ≤ κ.χ y ∧ κ.χ y ≤ 1 := fun y => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨κ', hκ'⟩ := W.exists_cut (C := L) hL.isClosed hO hLO
  let κ'' : W.Cut (Φ'.U ∩ Φ.U) := ⟨κ'.χ, κ'.smooth, κ'.supp.trans (hOU.trans (inter_comm _ _).subset), κ'.near⟩
  have sκ : ∀ y ∈ tsupport κ.χ, y ∈ O := fun y hy => hLO (by
    refine closure_minimal (fun z hz => ?_) hL.isClosed hy
    by_contra h; exact hz (κL z h))
  -- the map in the frames along the path
  let f : ℝ → X.S → V →L[ℝ] V' := fun t y => g.inFrames Φ Φ' y + (t * κ.χ y) • ((γ : V →L[ℝ] V') - g.inFrames Φ Φ' y)
  have f_near : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ O, y ∉ W.pts → ‖f t y - γ‖ < ε := fun t ht y hy hyW => by
    have e : f t y - (γ : V →L[ℝ] V') = (1 - t * κ.χ y) • (g.inFrames Φ Φ' y - γ) := by simp only [f]; module
    have h1 : 0 ≤ t * κ.χ y := mul_nonneg ht.1 (κI y).1
    have h2 : t * κ.χ y ≤ 1 := mul_le_one₀ ht.2 (κI y).1 (κI y).2
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans_lt (near y hy hyW)
  have f_J : ∀ t, ∀ y ∈ O, y ∉ W.pts → ∀ v, f t y (Φ.J₀.J v) = Φ'.J₀.J (f t y v) := fun t y hy hyW v => by
    have h1 := g.inFrames_J Φ Φ' (hOU hy).1 (hOU hy).2 hyW v
    simp only [f, _root_.add_apply, _root_.smul_apply, _root_.sub_apply, h1, map_add, map_smul, map_sub]
    congr 3; exact hJ v
  have bγ := g.bdd_inFrames Φ Φ' hφ hx hW
  have κ_end : ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → κ.χ (X.polar Φ.φ p) = 1 := by
    obtain ⟨s, hs⟩ := Φ.exists_ge (κ.near _ hW)
    exact ⟨s, fun p hp => (hs p hp).2.1.trans κ1⟩
  have bf : ∀ t, BddEnd fun p => f t (X.polar Φ.φ p) := fun t => by
    obtain ⟨s, hs⟩ := κ_end
    refine (bγ.add (((BddEnd.const (γ : V →L[ℝ] V')).add (bγ.clm (-ContinuousLinearMap.id ℝ (V →L[ℝ] V')))).clm (t • ContinuousLinearMap.id ℝ (V →L[ℝ] V')))).congr (s₁ := s) fun p hp => ?_
    change _ = g.inFrames Φ Φ' _ + (t * κ.χ _) • ((γ : V →L[ℝ] V') - g.inFrames Φ Φ' _)
    rw [hs p hp, mul_one, sub_eq_add_neg]; rfl
  have sf : ∀ t, ∀ y ∈ O, y ∉ W.pts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] V') ∞ (f t) y := fun t y hy hyW => by
    have h1 := g.smooth_inFrames Φ Φ' (hOU hy).1 (hOU hy).2 hyW
    exact h1.add ((contMDiffAt_const.mul (κ.smooth y)).smul (contMDiffAt_const.sub h1))
  -- the path and its inverse
  let δ : BunMap B B' := atEnd Φ Φ' hφ hx hΓ κ (fun y => (γ : V →L[ℝ] V') - g.inFrames Φ Φ' y) (fun y hy hyW => contMDiffAt_const.sub (g.smooth_inFrames Φ Φ' (κ.supp hy).1 (κ.supp hy).2 hyW))
    (((BddEnd.const (γ : V →L[ℝ] V')).add (bγ.clm (-ContinuousLinearMap.id ℝ (V →L[ℝ] V')))).congr (s₁ := 0) fun p _ => (sub_eq_add_neg _ _).symm) fun y hy hyW v => by
      have h1 := g.inFrames_J Φ Φ' (κ.supp hy).1 (κ.supp hy).2 hyW v
      simp only [_root_.sub_apply, h1, map_sub]
      congr 1; exact hJ v
  let q : ℝ → BunMap B B' := fun t => g.addSmul δ t
  have q_frame : ∀ t, ∀ y ∈ O, y ∉ W.pts → ∀ v, (q t).G y (Φ.Λ y v) = Φ'.Λ y (f t y v) := fun t y hy hyW v => by
    change g.G y (Φ.Λ y v) + t • (κ.χ y • Φ'.Λ y (((γ : V →L[ℝ] V') - g.inFrames Φ Φ' y) (Φ.Λ' y (Φ.Λ y v)))) = _
    rw [Φ.inv y (hOU hy).1 hyW, ← g.frame_inFrames Φ Φ' (hOU hy).1 (hOU hy).2 hyW]
    simp only [f, _root_.add_apply, _root_.smul_apply, _root_.sub_apply, map_add, map_smul, map_sub, smul_smul]
  have q_off : ∀ t, ∀ y ∉ L, (q t).G y = g.G y := fun t y hy => ContinuousLinearMap.ext fun v => by
    change g.G y v + t • (κ.χ y • _) = _
    rw [κL y hy, zero_smul, smul_zero, add_zero]
  have key : ∀ t : I, ∃ q' : BunMap B' B, IsInv (q t) q' ∧ IsInv q' (q t) := fun t => by
    have hxO' : Φ'.x ∈ W.Γ := hx ▸ hΓ
    have b1 : BddEnd fun p => g'.inFrames Φ' Φ (X.polar Φ'.φ p) := g'.bdd_inFrames Φ' Φ hφ.symm hx.symm (Or.inl hxO')
    have b2 : BddEnd fun p => ι (f t (X.polar Φ'.φ p)) := by rw [hφ]; exact (bf t).comp_smooth hι
    have hιJ : ∀ y ∈ O, y ∉ W.pts → ∀ w, ι (f t y) (Φ'.J₀.J w) = Φ.J₀.J (ι (f t y) w) := fun y hy hyW w => by
      obtain ⟨a1, a2⟩ := hinv _ (f_near t t.2 y hy hyW)
      conv_lhs => rw [← a2 w, ← f_J t y hy hyW, a1]
    let δ' : BunMap B' B := atEnd Φ' Φ hφ.symm hx.symm hxO' κ'' (fun y => ι (f t y) - g'.inFrames Φ' Φ y)
      (fun y hy hyW => (hι.contDiffAt.contMDiffAt.comp y (sf t y (κ'.supp hy) hyW)).sub (g'.smooth_inFrames Φ' Φ (κ''.supp hy).1 (κ''.supp hy).2 hyW))
      ((b2.add (b1.clm (-ContinuousLinearMap.id ℝ (V' →L[ℝ] V)))).congr (s₁ := 0) fun p _ => (sub_eq_add_neg _ _).symm) fun y hy hyW w => by
        simp only [_root_.sub_apply, map_sub, hιJ y (κ'.supp hy) hyW w, g'.inFrames_J Φ' Φ (κ''.supp hy).1 (κ''.supp hy).2 hyW w]
    have fr : ∀ y ∈ O, y ∉ W.pts → ∀ w, (g'.addSmul δ' 1).G y (Φ'.Λ y w) = Φ.Λ y (ι (f t y) w) := fun y hy hyW w => by
      change g'.G y (Φ'.Λ y w) + (1 : ℝ) • (κ'.χ y • Φ.Λ y ((ι (f t y) - g'.inFrames Φ' Φ y) (Φ'.Λ' y (Φ'.Λ y w)))) = _
      rw [Φ'.inv y (hOU hy).2 hyW, ← g'.frame_inFrames Φ' Φ (hOU hy).2 (hOU hy).1 hyW, one_smul]
      by_cases hyL : y ∈ L
      · rw [hκ' y hyL, one_smul, ← map_add, _root_.sub_apply, add_sub_cancel]
      · have h1 : f t y = g.inFrames Φ Φ' y := by simp only [f, κL y hyL, mul_zero, zero_smul, add_zero]
        obtain ⟨a1, a2⟩ := hinv _ (f_near t t.2 y hy hyW)
        have h2 : g'.inFrames Φ' Φ y w = ι (f t y) w := by
          conv_lhs => rw [← a2 w, h1]
          change Φ.Λ' y (g'.G y (Φ'.Λ y (g.inFrames Φ Φ' y _))) = _
          rw [g.frame_inFrames Φ Φ' (hOU hy).1 (hOU hy).2 hyW, i y hyW _ (Φ.proj_frame (hOU hy).1 hyW _), Φ.inv y (hOU hy).1 hyW, h1]
        rw [_root_.sub_apply, h2, sub_self, map_zero, smul_zero, add_zero]
    have off : ∀ y ∉ O, (g'.addSmul δ' 1).G y = g'.G y := fun y hy => ContinuousLinearMap.ext fun v => by
      change g'.G y v + (1 : ℝ) • (κ'.χ y • _) = _
      rw [image_eq_zero_of_notMem_tsupport (f := κ'.χ) fun h => hy (κ'.supp h), zero_smul, smul_zero, add_zero]
    refine ⟨g'.addSmul δ' 1, fun y hyW v hv => ?_, fun y hyW v hv => ?_⟩
    · by_cases hy : y ∈ O
      · rw [← hv, ← Φ.proj y (hOU hy).1 hyW, q_frame t y hy hyW, fr y hy hyW, (hinv _ (f_near t t.2 y hy hyW)).1]
      · rw [q_off t y fun h => hy (hLO h), off y hy, i y hyW v hv]
    · by_cases hy : y ∈ O
      · rw [← hv, ← Φ'.proj y (hOU hy).2 hyW, fr y hy hyW, q_frame t y hy hyW, (hinv _ (f_near t t.2 y hy hyW)).2]
      · rw [off y hy, q_off t y fun h => hy (hLO h), i' y hyW v hv]
  choose q' j j' using key
  have q_other : ∀ t, ∀ z ∈ W.pts, z ≠ Φ.x → ∀ᶠ y in 𝓝 z, (q t).G y = g.G y := fun t z hz hne => by
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hne (Φ.pt z (hOU (hLO h)).1 hz)] with y hy using q_off t y hy
  have in_q : ∀ t, ∀ y ∈ O, y ∉ W.pts → (q t).inFrames Φ Φ' y = f t y := fun t y hy hyW => ContinuousLinearMap.ext fun v => by
    change Φ'.Λ' y ((q t).G y (Φ.Λ y v)) = _
    rw [q_frame t y hy hyW, Φ'.inv y (hOU hy).2 hyW]
  have dq : ∀ t, DecaysTo W ((q t).term A A') := fun t z hz => by
    by_cases hne : z = Φ.x
    · subst hne
      refine decaysAt_term Φ Φ' hφ hx hA hA' hU hU' hW (γ₀ := (γ : V →L[ℝ] V')) (fun k m => ?_) fun t => ContinuousLinearMap.ext fun v => (hS t v).symm
      obtain ⟨s, hs⟩ := κ_end
      obtain ⟨s', hs'⟩ := Φ.exists_ge (hO.mem_nhds hxO)
      refine ((hγ k m).clm ((1 - t) • ContinuousLinearMap.id ℝ (V →L[ℝ] V'))).congr (s₁ := max s s') fun p hp => ?_
      have h1 := hs' p ((le_max_right _ _).trans hp)
      rw [in_q t _ h1.2.1 h1.2.2]
      change (1 - t) • (g.inFrames Φ Φ' _ - (γ : V →L[ℝ] V')) = g.inFrames Φ Φ' _ + (t * κ.χ _) • ((γ : V →L[ℝ] V') - g.inFrames Φ Φ' _) - γ
      rw [hs p ((le_max_left _ _).trans hp)]; module
    · obtain ⟨φ, hφz, h1⟩ := hd z hz
      obtain ⟨s, hs⟩ := hφz.exists_polar_nhds (q_other t z hz hne).eventually_nhds
      refine ⟨φ, hφz, fun k m => (h1 k m).congr (s₁ := s) fun p hp => ?_⟩
      have h2 : ∀ᶠ y in 𝓝 (X.polar φ p), (q t).G y = g.G y := (hs p hp).2
      have h3 : X.d (q t).G (X.polar φ p) = X.d g.G (X.polar φ p) := Filter.EventuallyEq.mfderiv_eq h2
      have h4 : (q t).term A A' (X.polar φ p) = g.term A A' (X.polar φ p) := by simp only [term, dG, h2.self_of_nhds, h3]
      rw [h4]
  refine ⟨q 1, q' 1, j 1, j' 1, dq 1, ?_, q_other 1, fun hE hE' r => ?_⟩
  · filter_upwards [hO.mem_nhds hxO, κ.near _ hW] with y hy hy1 hyW
    rw [in_q 1 y hy hyW]
    simp only [f, hy1, κ1, one_mul, one_smul]; abel
  · have h1 := glue_eq_of_linear (fun t => secE m hB hB' (j t) (j' t) (hℓ.trans (Nat.le_succ ℓ))) (fun t => formE m (j t) (j' t) hℓ) (A₀ := g.secMap m hB hB' (hℓ.trans (Nat.le_succ ℓ))) (D := δ.secMap m hB hB' (hℓ.trans (Nat.le_succ ℓ)))
      (Γ₀ := g.formMap m hℓ) (D' := δ.formMap m hℓ) (fun t v => sev_ext fun y hy => by
        change sev hB' _ m y ((q t).secMap m hB hB' _ v) = _
        rw [map_add, map_smul, secMap_apply, secMap_apply, secMap_apply]; rfl) (fun t v => ev_ext fun y hy u => by
        change B'.ev hℓ m y ((q t).formMap m hℓ v) u = _
        rw [map_add, map_smul, formMap_apply, formMap_apply, formMap_apply]; rfl) (fun t => near_crF (j t) (j' t) hA hA' hE hE' (dq t)) r
    refine Eq.trans (glue_congr _ _ (fun v => sev_ext fun y hy => ?_) (fun v => ev_ext fun y hy u => ?_) r) h1
    · change sev hB' _ m y (g.secMap m hB hB' _ v) = sev hB' _ m y ((q (0 : I)).secMap m hB hB' _ v)
      rw [secMap_apply, secMap_apply]
      change _ = g.G y _ + (0 : ℝ) • _
      rw [zero_smul, add_zero]
    · change B'.ev hℓ m y (g.formMap m hℓ v) u = B'.ev hℓ m y ((q (0 : I)).formMap m hℓ v) u
      rw [formMap_apply, formMap_apply]
      change _ = g.G y _ + (0 : ℝ) • _
      rw [zero_smul, add_zero]; rfl

end Flat

end BunMap

end SFT.Orientation
