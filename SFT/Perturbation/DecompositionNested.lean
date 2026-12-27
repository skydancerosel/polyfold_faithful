import SFT.Perturbation.Decomposition
import SFT.Perturbation.EndGluingNested
import SFT.Perturbation.StdStraightening
import SFT.Perturbation.CutGluing

/-!
# Nested decompositions, 1: discs, partners, continuation

Blueprint for the consistent perturbations, D1.C4.

* `IsStraightening ρ`: the properties of a straightening which the composition uses: `ρ_L(w) = w` for `s ≤ L + 1`; for `s > 0` it depends on `w` for `0 < s ≤ L + 3` only; it commutes with the shifts. **`isStraightening_stdRho`**.
* `mem_endDiscs`, `isTop_endDiscs`, `isOpen_dom_endDiscs`: the discs of holomorphic charts at the ends.
* **`symm_eq_of_germ`** (identity theorem): if `φ'(Θ(y)) = κ ψ(y)` near `x`, `|κ| ≥ 1`, then `Θ(ψ⁻¹(w/κ)) = φ'⁻¹(w)` for all `|w| < 1`.
* **`intertwines_deepMap`**: the map which is continued to the deep points of the discs (`deepMap`, for a gluing with a small radius) is holomorphic on the larger domain, also after a composition with a gluing at other ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

/-! ## 1. Straightenings -/

section Straightening

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- The properties of a straightening which are used here. -/
structure IsStraightening (ρ : EndStraightening H) : Prop where
  of_le : ∀ o ε L w (p : ℝ × ℝ), p.1 ≤ L + 1 → ρ o ε L w p = w p
  congr : ∀ o ε L w w', 0 < L → (∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ L + 3 → w p = w' p) → ∀ p : ℝ × ℝ, 0 < p.1 → ρ o ε L w p = ρ o ε L w' p
  shift : ∀ o ε L w (c : ℝ) (p : ℝ × ℝ), ρ o ε L (fun p => ((w p).1 + c, (w p).2)) p = ((ρ o ε L w p).1 + c, (ρ o ε L w p).2)

theorem isStraightening_stdRho [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] : IsStraightening (stdRho : EndStraightening H) where
  of_le o ε L w p hp := stdRho_of_le o ε L w hp
  shift o ε L w c p := stdRho_shift o ε L w c p
  congr o ε L w w' hL h p hp := by
    -- the map which is `w` for `s > 0` and `w'` for `s ≤ 0`
    have h1 : stdRho o ε L (fun q => if 0 < q.1 then w q else w' q) = stdRho o ε L w' := stdRho_congr o ε L fun q hq => by
      by_cases h0 : 0 < q.1
      · simp only [if_pos h0]; exact h q h0 hq
      · simp only [if_neg h0]
    rw [← h1]
    -- and the values for `s > 0` depend on the values for `s > 0` only
    have := nonempty_of_map w
    rcases o with _ | P
    · change w (min p.1 (L + 1), p.2) = if 0 < min p.1 (L + 1) then w (min p.1 (L + 1), p.2) else _
      rw [if_pos (lt_min hp (by linarith))]
    · change orbRho (stdLoop P.1) ε L w p = orbRho (stdLoop P.1) ε L (fun q => if 0 < q.1 then w q else w' q) p
      have h0 : ∀ t : ℝ, w (L, t) = (fun q : ℝ × ℝ => if 0 < q.1 then w q else w' q) (L, t) := fun t => by simp only [if_pos hL]
      obtain ⟨h1, h2, h3⟩ := slice_congr (G := stdLoop P.1) (ε := ε) (w := w) (w' := fun q : ℝ × ℝ => if 0 < q.1 then w q else w' q) h0
      have h4 := (slice_congr (G := stdLoop P.1) (ε := ε) (w := fun q : ℝ × ℝ => if 0 < q.1 then w q else w' q) (w' := w) fun t => (h0 t).symm).2.2
      by_cases hd : StrDom (stdLoop P.1) ε L w
      · rw [orbRho_of_dom hd, orbRho_of_dom (h3 hd)]
        simp only [joinCyl, endCyl, h1, h2, if_pos hp]
      · rw [orbRho, orbRho, if_neg hd, if_neg fun h => hd (h4 h)]
        simp only [if_pos (lt_min hp (show 0 < L + 1 by linarith))]

end Straightening

/-! ## 2. Discs at ends -/

section Discs

variable {I : Type} {Y : I → NodedSurface} {φ : ∀ e : (Σ b, (Y b).S), OpenPartialHomeomorph (Y e.1).S ℂ}

theorem mem_endDiscs {e : Σ b, (Y b).S} {y : (Y e.1).S} : (⟨e.1, y⟩ : Σ b, (Y b).S) ∈ (endDiscs φ).D e ↔ y ∈ (φ e).source ∧ ‖φ e y‖ < 1 := by
  constructor
  · rintro ⟨y', h, h'⟩
    obtain rfl := eq_of_heq (Sigma.mk.inj h').2
    exact h
  · exact fun h => ⟨y, h, rfl⟩

theorem exists_of_mem_endDiscs {e p : Σ b, (Y b).S} (h : p ∈ (endDiscs φ).D e) : ∃ y : (Y e.1).S, p = ⟨e.1, y⟩ ∧ y ∈ (φ e).source ∧ ‖φ e y‖ < 1 :=
  let ⟨y, h, h'⟩ := h; ⟨y, h'.symm, h⟩

theorem mem_target_of_isDiscs {U : Set (Σ b, (Y b).S)} {A : Set (Σ b, (Y b).S)} (h : (endDiscs φ).IsDiscs U A) {e : Σ b, (Y b).S} (he : e ∈ A) {z : ℂ} (hz : ‖z‖ < 1) : z ∈ (φ e).target := by
  obtain ⟨p, hp, h1⟩ := h.onto e he z hz
  obtain ⟨y, rfl, h2, -⟩ := exists_of_mem_endDiscs hp
  rw [endDiscs_h] at h1
  exact h1 ▸ (φ e).map_source h2

/-- The point of the disc with the coordinate `z`. -/
theorem symm_mem_endDiscs {U : Set (Σ b, (Y b).S)} {A : Set (Σ b, (Y b).S)} (h : (endDiscs φ).IsDiscs U A) {e : Σ b, (Y b).S} (he : e ∈ A) {z : ℂ} (hz : ‖z‖ < 1) :
    (⟨e.1, (φ e).symm z⟩ : Σ b, (Y b).S) ∈ (endDiscs φ).D e ∧ (endDiscs φ).h e ⟨e.1, (φ e).symm z⟩ = z := by
  have h1 := mem_target_of_isDiscs h he hz
  exact ⟨mem_endDiscs.2 ⟨(φ e).map_target h1, by rwa [(φ e).right_inv h1]⟩, by rw [endDiscs_h, (φ e).right_inv h1]⟩

/-- The topological conditions for the discs of charts. -/
theorem isTop_endDiscs {U A : Set (Σ b, (Y b).S)} (h : (endDiscs φ).IsDiscs U A) : (endDiscs φ).IsTop A where
  isOpen e _ := by
    refine isOpenMap_sigmaMk _ ?_
    have := (φ e).isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := 1))
    convert this using 1
    ext y; simp
  isClosed e he ρ hρ := by
    have h1 : {p | p ∈ (endDiscs φ).D e ∧ ‖(endDiscs φ).h e p‖ ≤ ρ} = (fun z => (⟨e.1, (φ e).symm z⟩ : Σ b, (Y b).S)) '' closedBall 0 ρ := by
      ext p
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨y, rfl, h3, h4⟩ := exists_of_mem_endDiscs h1
        rw [endDiscs_h] at h2
        exact ⟨φ e y, by simpa using h2, by simp only [(φ e).left_inv h3]⟩
      · rintro ⟨z, hz, rfl⟩
        have hz' : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz).trans_lt hρ
        obtain ⟨h3, h4⟩ := symm_mem_endDiscs h he hz'
        refine ⟨h3, ?_⟩
        change ‖(endDiscs φ).h e ⟨e.1, (φ e).symm z⟩‖ ≤ ρ
        rw [h4]; exact mem_closedBall_zero_iff.1 hz
    rw [h1]
    refine ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn ?_).isClosed
    exact continuous_sigmaMk.comp_continuousOn ((φ e).continuousOn_symm.mono fun z hz => mem_target_of_isDiscs h he ((mem_closedBall_zero_iff.1 hz).trans_lt hρ))
  cont e _ := by
    rintro p hp
    obtain ⟨y, rfl, h1, h2⟩ := exists_of_mem_endDiscs hp
    refine ContinuousAt.continuousWithinAt ?_
    refine (IsOpenEmbedding.sigmaMk (i := e.1)).continuousAt_iff.1 ?_
    exact ((φ e).continuousAt h1).congr (Eventually.of_forall fun y => (endDiscs_h φ e y).symm)

/-- The domain is open, if the set of the ends is finite. -/
theorem isOpen_dom_endDiscs {r : ℝ} {𝔓 : EndPairs (Σ b, (Y b).S)} (hd : (endDiscs φ).IsDiscs univ 𝔓.A) (hA : 𝔓.A.Finite) (hr : 0 < r) (hr1 : r ≤ 1)
    (hc : ∀ e ∈ 𝔓.A, ‖𝔓.c e‖ < r ^ 2) : IsOpen (𝔓.dom (endDiscs φ) r univ) := by
  have e : 𝔓.dom (endDiscs φ) r univ = ⋂ e ∈ 𝔓.A, {p | 𝔓.c e ≠ 0 → ¬ (p ∈ (endDiscs φ).D e ∧ ‖(endDiscs φ).h e p‖ ≤ ‖𝔓.c e‖ / r)} := by
    ext p
    simp only [EndPairs.dom, mem_ofPred_eq, mem_univ, true_and, mem_iInter, not_and, not_le, div_lt_iff₀' hr]
  rw [e]
  refine hA.isOpen_biInter fun e he => ?_
  by_cases h0 : 𝔓.c e = 0
  · simp [h0]
  · have h1 : ‖𝔓.c e‖ / r < 1 := by
      rw [div_lt_one hr]
      have := hc e he
      nlinarith
    have h2 := ((isTop_endDiscs hd).isClosed e he _ h1).isOpen_compl
    convert h2 using 1
    ext p
    exact ⟨fun h => h h0, fun h _ => h⟩

/-- **The partner map** `p ↦ φ'⁻¹(c / φ(p))` is holomorphic. -/
theorem intertwines_partner {X X' : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {φ' : OpenPartialHomeomorph X'.S ℂ} {x : X.S} {x' : X'.S} (hφ : X.IsHolChart φ x) (hφ' : X'.IsHolChart φ' x') {c : ℂ} {p : X.S} (hp : p ∈ φ.source) (h0 : φ p ≠ 0)
    (ht : c / φ p ∈ φ'.target) : Intertwines X.j X'.j (fun q => φ'.symm (c / φ q)) p := by
  have hh : HolFun X.j φ p := ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ p, (hφ.2.2 p hp).1.hasMFDerivAt, (hφ.2.2 p hp).2⟩
  exact (hh.comp (g := fun z => c / z) ((differentiableAt_const _).div differentiableAt_id h0)).intertwines_symm hφ' (fun z hz => (hφ'.smooth_symm z hz).contMDiffWithinAt) ht

end Discs

/-! ## 3. The identity theorem in a disc -/

section Germ

variable {X Y : NodedSurface} {ψ : OpenPartialHomeomorph X.S ℂ} {φ : OpenPartialHomeomorph Y.S ℂ} {x : X.S} {Θ : X.S → Y.S} {κ : ℂ}

/-- **A relation between two holomorphic coordinates which holds near the centre holds in the whole disc.** -/
theorem symm_eq_of_germ (hψ : X.IsHolChart ψ x) (hφ : Y.IsHolChart φ (Θ x)) (hψt : ball 0 1 ⊆ ψ.target) (hφt : ball 0 1 ⊆ φ.target) (hκ : 1 ≤ ‖κ‖)
    (hol : ∀ y ∈ ψ.source, ‖ψ y‖ < 1 → Intertwines X.j Y.j Θ y) (hg : ∀ᶠ y in 𝓝 x, φ (Θ y) = κ * ψ y) {w : ℂ} (hw : ‖w‖ < 1) : Θ (ψ.symm (w / κ)) = φ.symm w := by
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hκ)
  have hdiv : ∀ w ∈ ball (0 : ℂ) 1, w / κ ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hκ).trans_lt hw
  have hhol : ∀ w ∈ ball (0 : ℂ) 1, Intertwines X.j Y.j Θ (ψ.symm (w / κ)) := fun w hw => by
    have h1 := hψt (hdiv w hw)
    exact hol _ (ψ.map_target h1) (by rw [ψ.right_inv h1]; exact mem_ball_zero_iff.1 (hdiv w hw))
  have hcf : ∀ w ∈ ball (0 : ℂ) 1, ContinuousAt (fun w => Θ (ψ.symm (w / κ))) w := fun w hw =>
    ContinuousAt.comp (g := Θ) (hhol w hw).choose_spec.1.continuousAt (ContinuousAt.comp (g := ψ.symm) (ψ.continuousAt_symm (hψt (hdiv w hw))) (continuousAt_id.div_const κ))
  let u : Set ℂ := interior {w | Θ (ψ.symm (w / κ)) = φ.symm w}
  have hx0 : ψ.symm 0 = x := by rw [← hψ.2.1, ψ.left_inv hψ.1]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  suffices h : ball (0 : ℂ) 1 ⊆ u from interior_subset (s := {w | Θ (ψ.symm (w / κ)) = φ.symm w}) (h (mem_ball_zero_iff.2 hw))
  refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset isOpen_interior ⟨0, h0, ?_⟩ ?_
  · refine mem_interior_iff_mem_nhds.2 ?_
    have h1 : Tendsto (fun w : ℂ => ψ.symm (w / κ)) (𝓝 0) (𝓝 x) := by
      have := ContinuousAt.comp (g := ψ.symm) (x := (0 : ℂ)) (f := fun w => w / κ) (ψ.continuousAt_symm (hψt (hdiv 0 h0))) (continuousAt_id.div_const κ)
      have h2 : Tendsto (fun w : ℂ => ψ.symm (w / κ)) (𝓝 0) (𝓝 (ψ.symm (0 / κ))) := this
      rwa [zero_div, hx0] at h2
    have h2 : Tendsto (fun w : ℂ => Θ (ψ.symm (w / κ))) (𝓝 0) (𝓝 (Θ x)) := by
      have h3 : Tendsto (fun w : ℂ => Θ (ψ.symm (w / κ))) (𝓝 0) (𝓝 (Θ (ψ.symm (0 / κ)))) := hcf 0 h0
      rwa [zero_div, hx0] at h3
    filter_upwards [h1.eventually hg, h2.eventually (φ.open_source.mem_nhds hφ.1), isOpen_ball.mem_nhds h0] with w a1 a2 a3
    rw [ψ.right_inv (hψt (hdiv w a3)), mul_div_cancel₀ _ hκ0] at a1
    rw [← a1, φ.left_inv a2, a1]
  · rintro w₀ ⟨h1, h2⟩
    have e0 : Θ (ψ.symm (w₀ / κ)) = φ.symm w₀ := by
      refine tendsto_nhds_unique_of_frequently_eq (hcf w₀ h2) (φ.continuousAt_symm (hφt h2)) ?_
      exact (mem_closure_iff_frequently.1 h1).mono fun w hw => interior_subset (s := {w | Θ (ψ.symm (w / κ)) = φ.symm w}) hw
    have h3 : ∀ᶠ w in 𝓝 w₀, w ∈ ball (0 : ℂ) 1 ∧ Θ (ψ.symm (w / κ)) ∈ φ.source :=
      Filter.Eventually.and (isOpen_ball.mem_nhds h2) ((hcf w₀ h2).eventually (φ.open_source.mem_nhds (by change Θ (ψ.symm (w₀ / κ)) ∈ _; rw [e0]; exact φ.map_target (hφt h2))))
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
    have h5 : DifferentiableOn ℂ (fun w => φ (Θ (ψ.symm (w / κ)))) (ball w₀ ε) := fun w hw => by
      obtain ⟨b1, b2⟩ := h4 w hw
      have b3 := HolFun.differentiableAt (H := fun q => φ (Θ q)) hψ (hψt (hdiv w b1)) (holFun_of_intertwines hφ (hhol w b1) b2)
      exact (DifferentiableAt.comp (g := fun v => φ (Θ (ψ.symm v))) w b3 (differentiableAt_id.div_const κ)).differentiableWithinAt
    obtain ⟨w₁, k1, k2⟩ := mem_closure_iff_nhds.1 h1 _ (ball_mem_nhds w₀ hε)
    have h6 := (h5.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id (convex_ball w₀ ε).isPreconnected k1 (by
      filter_upwards [isOpen_interior.mem_nhds k2, isOpen_ball.mem_nhds k1] with w a1 a2
      have a3 : Θ (ψ.symm (w / κ)) = φ.symm w := interior_subset (s := {w | Θ (ψ.symm (w / κ)) = φ.symm w}) a1
      simp only [a3, φ.right_inv (hφt (h4 w a2).1)])
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [ball_mem_nhds w₀ hε] with w hw
    have h7 : φ (Θ (ψ.symm (w / κ))) = w := h6 hw
    change Θ (ψ.symm (w / κ)) = φ.symm w
    rw [← h7, φ.left_inv (h4 w hw).2, h7]

end Germ

/-! ## 4. The continued map is holomorphic -/

section Deep

variable {I : Type} {Y : I → NodedSurface} {φ : ∀ e : (Σ b, (Y b).S), OpenPartialHomeomorph (Y e.1).S ℂ} {S' E' : Type} {X : NodedSurface} {s r : ℝ} {U : Set S'} {𝔇 : EndDiscs S' E'} {𝔓 : EndPairs E'} {Θ : S' → X.S} {R : Set X.S}
  {π : (Σ b, (Y b).S) → S'} {W : Set (Σ b, (Y b).S)} {B : Set (Σ b, (Y b).S)} {σ : (Σ b, (Y b).S) → Σ b, (Y b).S} {ε : (Σ b, (Y b).S) → E'}

/-- **The continued map is holomorphic on the larger domain.** `Θ` is the gluing with the small radius `s` at the pairs `𝔓`, `deepMap 𝔓 𝔇 s Θ` its continuation to the domain for the radius `r`; `π` is a map onto the surface with the ends `𝔓`, for example a gluing at other ends (or the identity), such that `Θ ∘ π` is holomorphic. `B` are the ends of the source which correspond to those of `𝔓`. -/
theorem intertwines_deepMap (H : IsEndGluing s U 𝔇 𝔓 Θ R) (hs : 0 < s) (hs1 : s < 1) (hr1 : r ≤ 1) (hd : (endDiscs φ).IsDiscs univ B) (hBf : B.Finite) (hφ : ∀ e ∈ B, (Y e.1).IsHolChart (φ e) e.2) (hW : IsOpen W) (hWU : ∀ p ∈ W, π p ∈ U) (hBW : ∀ e ∈ B, (endDiscs φ).D e ⊆ W)
    (hB : ∀ e ∈ B, ε e ∈ 𝔓.A ∧ σ e ∈ B ∧ ε (σ e) = 𝔓.σ (ε e)) (hsurj : ∀ e' ∈ 𝔓.A, ∃ e ∈ B, ε e = e')
    (hD : ∀ e ∈ B, ∀ p ∈ (endDiscs φ).D e, π p ∈ 𝔇.D (ε e) ∧ 𝔇.h (ε e) (π p) = (endDiscs φ).h e p) (hback : ∀ e ∈ B, ∀ p ∈ W, π p ∈ 𝔇.D (ε e) → p ∈ (endDiscs φ).D e)
    (hol : ∀ i y, (⟨i, y⟩ : Σ b, (Y b).S) ∈ W → π ⟨i, y⟩ ∈ 𝔓.dom 𝔇 s U → Intertwines (Y i).j X.j (fun y => Θ (π ⟨i, y⟩)) y)
    {i : I} {y : (Y i).S} (hyW : (⟨i, y⟩ : Σ b, (Y b).S) ∈ W) (hy : π ⟨i, y⟩ ∈ 𝔓.dom 𝔇 r U) : Intertwines (Y i).j X.j (fun y => deepMap 𝔓 𝔇 s Θ (π ⟨i, y⟩)) y := by
  -- the set of the points which are mapped to the small domain is open
  let 𝔓' : EndPairs (Σ b, (Y b).S) := ⟨B, σ, fun e => 𝔓.c (ε e)⟩
  have hdom : ∀ p ∈ W, π p ∈ 𝔓.dom 𝔇 s U ↔ p ∈ 𝔓'.dom (endDiscs φ) s univ := fun p hp => by
    constructor
    · intro h
      refine ⟨mem_univ _, fun e he hce hpe => ?_⟩
      obtain ⟨h1, h2⟩ := hD e he p hpe
      rw [← h2]; exact h.2 _ (hB e he).1 hce h1
    · intro h
      refine ⟨hWU p hp, fun e' he' hce hpe => ?_⟩
      obtain ⟨e, he, rfl⟩ := hsurj e' he'
      have h1 := hback e he p hp hpe
      rw [(hD e he p h1).2]; exact h.2 e he hce h1
  have ho : IsOpen (𝔓'.dom (endDiscs φ) s univ) := isOpen_dom_endDiscs (𝔓 := 𝔓') hd hBf hs hs1.le fun e he => H.pairs.c_lt _ (hB e he).1
  have hnear : ∀ {V : Set (Σ b, (Y b).S)}, IsOpen V → (⟨i, y⟩ : Σ b, (Y b).S) ∈ V → ∀ᶠ y' in 𝓝 y, (⟨i, y'⟩ : Σ b, (Y b).S) ∈ V := fun hV h => continuous_sigmaMk.continuousAt.preimage_mem_nhds (hV.mem_nhds h)
  by_cases hs' : π ⟨i, y⟩ ∈ 𝔓.dom 𝔇 s U
  · refine (hol i y hyW hs').congr ?_
    filter_upwards [hnear ho ((hdom _ hyW).1 hs'), hnear hW hyW] with y' h1 h2
    exact IsEndGluing.deepMap_of_dom ((hdom _ h2).2 h1)
  obtain ⟨e', he', hce, hpe', h3⟩ : ∃ e' ∈ 𝔓.A, 𝔓.c e' ≠ 0 ∧ π ⟨i, y⟩ ∈ 𝔇.D e' ∧ s * ‖𝔇.h e' (π ⟨i, y⟩)‖ ≤ ‖𝔓.c e'‖ := by
    by_contra hcon
    push Not at hcon
    exact hs' ⟨hWU _ hyW, hcon⟩
  obtain ⟨e, he, rfl⟩ := hsurj e' he'
  have hpe := hback e he _ hyW hpe'
  have h7 := hy.2 _ he' hce hpe'
  rw [(hD e he _ hpe).2] at h3 h7
  obtain ⟨y₁, h4, h5, h6⟩ := exists_of_mem_endDiscs hpe
  obtain ⟨rfl, h4⟩ := Sigma.mk.inj h4
  obtain rfl := eq_of_heq h4
  rw [endDiscs_h] at h3 h7
  have h0 : 0 < ‖φ e y‖ := by
    rcases (norm_nonneg (φ e y)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h7; exact absurd h7 (not_lt.2 (norm_nonneg _))
    · exact h0
  obtain ⟨-, hσ, hεσ⟩ := hB e he
  have hlt := H.pairs.c_lt _ he'
  have h8 : ‖φ e y‖ < s := by
    have := h3.trans_lt hlt
    rw [pow_two] at this
    exact lt_of_mul_lt_mul_left this hs.le
  have hc0 : 0 < ‖𝔓.c (ε e)‖ := norm_pos_iff.2 hce
  -- the partner of a point near `y`
  have part : ∀ y' ∈ (φ e).source, ‖φ e y'‖ < s → ‖𝔓.c (ε e)‖ < ‖φ e y'‖ →
      (⟨(σ e).1, (φ (σ e)).symm (𝔓.c (ε e) / φ e y')⟩ : Σ b, (Y b).S) ∈ W ∧ π ⟨(σ e).1, (φ (σ e)).symm (𝔓.c (ε e) / φ e y')⟩ ∈ 𝔓.dom 𝔇 s U ∧
        deepMap 𝔓 𝔇 s Θ (π ⟨e.1, y'⟩) = Θ (π ⟨(σ e).1, (φ (σ e)).symm (𝔓.c (ε e) / φ e y')⟩) := by
    intro y' k1 k2 k3
    have k0 : 0 < ‖φ e y'‖ := (norm_nonneg _).trans_lt k3
    have k4 : ‖𝔓.c (ε e) / φ e y'‖ < 1 := by rw [norm_div, div_lt_one k0]; exact k3
    obtain ⟨k5, k6⟩ := symm_mem_endDiscs hd hσ k4
    obtain ⟨k7, k8⟩ := hD _ hσ _ k5
    rw [k6] at k8
    rw [hεσ] at k7 k8
    have k9 : (⟨e.1, y'⟩ : Σ b, (Y b).S) ∈ (endDiscs φ).D e := mem_endDiscs.2 ⟨k1, k2.trans hs1⟩
    obtain ⟨l1, l2⟩ := hD e he _ k9
    rw [endDiscs_h] at l2
    have l3 : 𝔇.h (ε e) (π ⟨e.1, y'⟩) * 𝔇.h (𝔓.σ (ε e)) (π ⟨(σ e).1, (φ (σ e)).symm (𝔓.c (ε e) / φ e y')⟩) = 𝔓.c (ε e) := by rw [l2, k8, mul_div_cancel₀ _ (norm_pos_iff.1 k0)]
    have k10 := hBW _ hσ k5
    have k11 : π ⟨(σ e).1, (φ (σ e)).symm (𝔓.c (ε e) / φ e y')⟩ ∈ 𝔓.dom 𝔇 s U := ⟨hWU _ k10, fun e'' he'' _ hp'' => by
      obtain rfl := H.discs.disj _ (H.pairs.mem _ he') e'' he'' _ k7 hp''
      rw [H.pairs.c_σ _ he', k8, norm_div, ← mul_div_assoc, lt_div_iff₀ k0]
      nlinarith⟩
    refine ⟨k10, k11, ?_⟩
    by_cases l4 : s * ‖φ e y'‖ ≤ ‖𝔓.c (ε e)‖
    · exact H.deepMap_of_deep ⟨he', hce, l1, by rw [l2, one_mul]; exact k3.le, by rw [l2]; exact l4⟩ k7 l3
    · have l5 : π ⟨e.1, y'⟩ ∈ 𝔓.dom 𝔇 s U := ⟨hWU _ (hBW e he k9), fun e'' he'' _ hp'' => by
        obtain rfl := H.discs.disj _ he' e'' he'' _ l1 hp''
        rw [l2]; exact not_le.1 l4⟩
      rw [IsEndGluing.deepMap_of_dom l5]
      refine (H.eq_iff _ l5 _ k11).2 (Or.inr ⟨ε e, he', hce, ⟨l1, by rw [l2]; exact k2⟩, ⟨k7, ?_⟩, l3⟩)
      rw [k8, norm_div, div_lt_iff₀ k0]; exact not_le.1 l4
  have h9 : ‖𝔓.c (ε e)‖ < ‖φ e y‖ := h7.trans_le (mul_le_of_le_one_left (norm_nonneg _) hr1)
  have h10 : ‖𝔓.c (ε e) / φ e y‖ < 1 := by rw [norm_div, div_lt_one h0]; exact h9
  obtain ⟨b1, b2, -⟩ := part y h5 h8 h9
  have h13 := Intertwines.comp (θ := fun q => (φ (σ e)).symm (𝔓.c (ε e) / φ e q)) (hol _ _ b1 b2) (intertwines_partner (hφ e he) (hφ _ hσ) h5 (norm_pos_iff.1 h0) (mem_target_of_isDiscs hd hσ h10))
  refine h13.congr ?_
  have hc := (φ e).continuousAt h5
  filter_upwards [(φ e).open_source.mem_nhds h5, hc.norm.eventually (gt_mem_nhds h8), hc.norm.eventually (lt_mem_nhds h9)] with y' a b c using (part y' a b c).2.2

end Deep

end SFT
