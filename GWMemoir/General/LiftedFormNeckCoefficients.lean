import GWMemoir.General.LiftedFormNeckReadings

/-!
# The coefficients of `Γ` and the values far out in the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6 and the proof of Proposition 3.39.

* **`exists_smooth_coefficient`**: a smooth family `Γ(t) : T_{f(t)}Q → T_{g(t)}Q` of linear maps, `t ∈ TQ`, read in
  charts of `Q`, agrees near a given vector with a smooth function on `E × E`;
* `eventually_neckPairRem_lt`: the remainders of the pairs `(u, η)` are uniformly small far out in a neck, for `η`
  near a given section;
* **`GoodData.eventually_pair_mem`**: if `a_x = 0` at `z = x₀`, the pairs `(⊕_a u, ⊕_a η)` at the points of the neck
  with `s ≥ S`, `s ≤ R/2 + M` are close to the pair at the nodal point, uniformly for `z` near `x₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas GWMemoir.P1soHolChart SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The coefficients -/

/-- **A smooth family of linear maps between tangent spaces of `Q`, read in charts.** -/
theorem exists_smooth_coefficient {O : Set (TangentBundle 𝓘(ℝ, E) Q)} (hOo : IsOpen O)
    {f g : TangentBundle 𝓘(ℝ, E) Q → Q} {Γ : TangentBundle 𝓘(ℝ, E) Q → E →L[ℝ] E}
    (hf : ∀ t ∈ O, ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ f t)
    (hg : ∀ t ∈ O, ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ g t)
    (hΓ : ∀ t ∈ O, ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC f g Γ t) t)
    {ψ ψf ψg : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hψf : ψf ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hψg : ψg ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    {q₀ : Q} {v₀ : E} (hO : (⟨q₀, v₀⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O) (hq : q₀ ∈ ψ.source)
    (hfs : f ⟨q₀, v₀⟩ ∈ ψf.source) (hgs : g ⟨q₀, v₀⟩ ∈ ψg.source) :
    ∃ Φ : E × E → E →L[ℝ] E, ContDiff ℝ ∞ Φ ∧ ∀ᶠ p in 𝓝 (ψ q₀, rd ψ q₀ v₀), ∀ (q : Q) (v : E), q ∈ ψ.source →
      (ψ q, rd ψ q v) = p → (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O ∧ g ⟨q, v⟩ ∈ ψg.source ∧
        ∀ e, Φ p (rd ψf (f ⟨q, v⟩) e) = rd ψg (g ⟨q, v⟩) (Γ ⟨q, v⟩ e) := by
  set p₀ : E × E := (ψ q₀, rd ψ q₀ v₀) with hp₀
  have e₀ : tvec ψ p₀ = (⟨q₀, v₀⟩ : TangentBundle 𝓘(ℝ, E) Q) := tvec_read hψ hq v₀
  have ht₀ : p₀.1 ∈ ψ.target := ψ.map_source hq
  have hts : ContinuousAt (tvec ψ) p₀ := (contMDiffAt_tvec hψ ht₀).continuousAt
  -- the open condition
  let G : Set (E × E) := {p | p.1 ∈ ψ.target ∧ tvec ψ p ∈ O ∧ f (tvec ψ p) ∈ ψf.source ∧ g (tvec ψ p) ∈ ψg.source}
  have hG : ∀ᶠ p in 𝓝 p₀, p ∈ G := by
    have h1 : ∀ᶠ p : E × E in 𝓝 p₀, p.1 ∈ ψ.target := continuousAt_fst.eventually (ψ.open_target.mem_nhds ht₀)
    have h2 : ∀ᶠ p in 𝓝 p₀, tvec ψ p ∈ O := hts.eventually (hOo.mem_nhds (by rw [e₀]; exact hO))
    have h3 : ∀ᶠ p in 𝓝 p₀, f (tvec ψ p) ∈ ψf.source :=
      (ContinuousAt.comp (g := f) (hf _ (by rw [e₀]; exact hO)).continuousAt hts).eventually
        (ψf.open_source.mem_nhds (by simp only [Function.comp_apply, e₀]; exact hfs))
    have h4 : ∀ᶠ p in 𝓝 p₀, g (tvec ψ p) ∈ ψg.source :=
      (ContinuousAt.comp (g := g) (hg _ (by rw [e₀]; exact hO)).continuousAt hts).eventually
        (ψg.open_source.mem_nhds (by simp only [Function.comp_apply, e₀]; exact hgs))
    filter_upwards [h1, h2, h3, h4] with p a b c d using ⟨a, b, c, d⟩
  obtain ⟨G', hG'G, hG'o, hp₀G⟩ := _root_.mem_nhds_iff.1 hG
  let R : E × E → E →L[ℝ] E := fun p =>
    (rd ψg (g (tvec ψ p))).comp ((Γ (tvec ψ p)).comp (rdInv ψf (f (tvec ψ p))))
  have hR : ContDiffOn ℝ ∞ R G' := fun p hp => by
    obtain ⟨a, b, c, d⟩ := hG'G hp
    have t := contMDiffAt_tvec hψ a
    have h1 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E →L[ℝ] E) ∞ R p :=
      contMDiffAt_read (f := fun p => f (tvec ψ p)) (g := fun p => g (tvec ψ p)) (φ := fun p => Γ (tvec ψ p))
        (ContMDiffAt.comp p (hf _ b) t) (ContMDiffAt.comp p (hg _ b) t) ((hΓ _ b).comp p t) hψf hψg c d
    exact (contMDiffAt_iff_contDiffAt.1 h1).contDiffWithinAt
  obtain ⟨Φ, hΦ, N, hN, hpN, hNG, he⟩ := exists_smooth_eqOn_nhds_vec hG'o (isCompact_singleton (x := p₀))
    (singleton_subset_iff.2 hp₀G) hR
  refine ⟨Φ, hΦ, ?_⟩
  filter_upwards [hN.mem_nhds (hpN rfl)] with p hp q v hq' hqp
  have e : tvec ψ p = (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) := by rw [← hqp]; exact tvec_read hψ hq' v
  obtain ⟨a, b, c, d⟩ := hG'G (hNG hp)
  rw [e] at b c d
  refine ⟨b, d, fun w => ?_⟩
  rw [he hp]
  change rd ψg (g (tvec ψ p)) (Γ (tvec ψ p) (rdInv ψf (f (tvec ψ p)) _)) = _
  rw [e, rdInv_rd hψf c]

/-! ## 2. The pairs far out in a neck -/

section Far

variable {m : ℕ} {S : NodalSurface m} {u : S.S → Q} {A : HolAtlas (E := E) S u} {δ : ℕ → ℝ}
  (h : IsCentre A δ) (x : nodalPts S)

/-- The points of the neck converge to the nodal point, uniformly. -/
lemma tendsto_neckPt {O : Set S.S} (hO : O ∈ 𝓝 x.1) : ∃ s₀, 0 ≤ s₀ ∧ ∀ p : ℝ × ℝ, s₀ ≤ p.1 → A.neckPt x p ∈ O := by
  have h0 : (0 : ℂ) ∈ (A.neck x).target := by
    have := (A.neck x).map_source (A.neck_mem x)
    rwa [A.neck_zero] at this
  have h1 : (A.neck x).symm 0 = x.1 := by rw [← A.neck_zero x]; exact (A.neck x).left_inv (A.neck_mem x)
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), (A.neck x).symm z ∈ O := ((A.neck x).continuousAt_symm h0).eventually (by rw [h1]; exact hO)
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 h2
  have h4 : Tendsto (fun s : ℝ => Real.exp (-2 * Real.pi * s)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]) tendsto_id
  obtain ⟨s₁, h5⟩ := (h4.eventually (gt_mem_nhds hr)).exists_forall_of_atTop
  refine ⟨max s₁ 0, le_max_right _ _, fun p hp => h3 ?_⟩
  rw [dist_zero_right, norm_expPolar]
  exact h5 _ ((le_max_left _ _).trans hp)

include h in
/-- **The remainders of the pairs `(u, η)` are small far out in the neck**, uniformly for `η` near `η₀`. -/
theorem eventually_neckPairRem_lt (v₀ : h.sections 0) {r : ℝ} (hr : 0 < r) :
    ∃ s₀, 0 ≤ s₀ ∧ ∀ᶠ v in 𝓝 v₀, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ‖A.neckPairRem (h.sec v) x p‖ < r := by
  have hu := h.smooth.continuous
  have hs : u x.1 ∈ (A.neckQ x).source := A.neck_image x _ (A.neck_mem x)
  have c1 : ContinuousAt (fun p : h.sections 0 × S.S => (A.neckQ x (u p.2), rd (A.neckQ x) (u p.2) (h.sec p.1 p.2)))
      (v₀, x.1) := by
    refine ContinuousAt.prodMk ?_ (HolAtlas.continuousAt_readSec (h0 := h.pos.le) (hmono := h.mono) hu
      (A.neckQ_mem x) v₀ hs)
    exact ContinuousAt.comp (g := A.neckQ x) (f := fun p : h.sections 0 × S.S => u p.2) ((A.neckQ x).continuousAt hs)
      (hu.continuousAt.comp continuousAt_snd)
  have c2 : ContinuousAt (fun p : h.sections 0 × S.S => (A.neckQ x (u x.1), rd (A.neckQ x) (u x.1) (h.sec p.1 x.1)))
      (v₀, x.1) := by
    refine ContinuousAt.comp (g := fun p : h.sections 0 × S.S => (A.neckQ x (u p.2), rd (A.neckQ x) (u p.2) (h.sec p.1 p.2)))
      (f := fun p : h.sections 0 × S.S => (p.1, x.1)) (x := (v₀, x.1)) c1 (continuousAt_fst.prodMk continuousAt_const)
  have c3 := (c1.sub c2).norm
  have c4 := c3.eventually_lt continuousAt_const (show _ < r by simpa using hr)
  rw [nhds_prod_eq] at c4
  obtain ⟨U, hU, O, hO, h1⟩ := Filter.eventually_prod_iff.1 c4
  obtain ⟨s₀, h2, h3⟩ := tendsto_neckPt (A := A) x (O := {y | O y}) hO
  refine ⟨s₀, h2, hU.mono fun v hv p hp => ?_⟩
  have h4 := h1 hv (h3 p hp)
  rw [neckPairRem, A.edgeCut_one x (h2.trans hp), one_smul]
  exact h4

include h in
/-- The value of `(u, η)` at the nodal point depends continuously on `η`. -/
lemma continuousAt_neckPairConst (v₀ : h.sections 0) : ContinuousAt (fun v => A.neckPairConst (h.sec v) x) v₀ := by
  have hs : u x.1 ∈ (A.neckQ x).source := A.neck_image x _ (A.neck_mem x)
  refine continuousAt_const.prodMk ?_
  exact ContinuousAt.comp (g := fun p : h.sections 0 × S.S => rd (A.neckQ x) (u p.2) (h.sec p.1 p.2))
    (f := fun v : h.sections 0 => (v, x.1)) (x := v₀)
    (HolAtlas.continuousAt_readSec (h0 := h.pos.le) (hmono := h.mono) h.smooth.continuous (A.neckQ_mem x) v₀ hs)
    (continuousAt_id.prodMk continuousAt_const)

end Far

/-! ## 3. The lifted family -/

namespace GoodData

variable {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}
  {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {X : ScBanach} {N : Set (X 0)} (hN : IsOpen N) {x₀ : X 0} (hx₀ : x₀ ∈ N)
  {q : X 0 → D.params o hβ} (hq : IsScSmooth N fun z => (q z).1)

include hN hx₀ hq

/-- The neck at `x` is long, or `a_x = 0`, for `z` near a point with `a_x = 0`. -/
lemma eventually_neckLen {x : nodalPts α.dom} (h0 : (gl (q x₀)).toPlumbing.at' x = 0) (C : ℝ) :
    ∀ᶠ z in 𝓝 x₀, (gl (q z)).toPlumbing.at' x ≠ 0 → C ≤ neckLen (q z) x := by
  have hc : ContinuousAt (fun z => (q z).1) x₀ := (continuousOn_of_isScSmooth hq).continuousAt (hN.mem_nhds hx₀)
  have h1 : (gl (q x₀)).1 (nodeOf x) = 0 := by by_contra h1; exact at_ne_zero_iff.2 h1 h0
  have h2 : ContinuousAt (fun z => (gl (q z)).1 (nodeOf x)) x₀ :=
    ((continuous_apply (nodeOf x)).comp continuous_fst).continuousAt.comp (f := fun z => (q z).1) hc
  have h2' : Tendsto (fun z => (gl (q z)).1 (nodeOf x)) (𝓝 x₀) (𝓝 0) := h1 ▸ h2
  have h3 := h2'.eventually (eventually_le_glLength C)
  exact h3.mono fun z hz h => hz (at_ne_zero_iff.1 h)

/-- **The pairs `(⊕_a u, ⊕_a η)` far out in the neck are close to the pair at the nodal point.** -/
theorem eventually_pair_mem {x : nodalPts α.dom} (h0 : (gl (q x₀)).toPlumbing.at' x = 0) (M : ℕ) {O : Set (E × E)}
    (hO : O ∈ 𝓝 (D.A.neckPairConst (D.secOf (q x₀).1) x)) :
    ∃ s₀, 1 ≤ s₀ ∧ ∀ᶠ z in 𝓝 x₀, ((gl (q z)).toPlumbing.at' x ≠ 0 → M + 1 ≤ neckLen (q z) x / 2) ∧
      ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ((gl (q z)).toPlumbing.at' x ≠ 0 → p.1 ≤ neckLen (q z) x / 2 + M) →
        D.A.neckPairConst (D.secOf (q z).1) x + wideGlue β M ((gl (q z)).1 (nodeOf x))
          (D.A.neckPairRem (D.secOf (q z).1) x) (D.A.neckPairRem (D.secOf (q z).1) (partner x)) p ∈ O := by
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  have hsec : ContinuousAt (fun z => D.incE (q z).1.2.2) x₀ :=
    (D.incE.continuous.comp (continuous_snd.comp continuous_snd)).continuousAt.comp (f := fun z => (q z).1)
      ((continuousOn_of_isScSmooth hq).continuousAt (hN.mem_nhds hx₀))
  obtain ⟨s₁, -, h1⟩ := eventually_neckPairRem_lt D.centre x (D.incE (q x₀).1.2.2) (half_pos hr)
  obtain ⟨s₂, -, h2⟩ := eventually_neckPairRem_lt D.centre (partner x) (D.incE (q x₀).1.2.2) (half_pos hr)
  have h3 := (ContinuousAt.comp (g := fun v => D.A.neckPairConst (D.centre.sec v) x) (f := fun z => D.incE (q z).1.2.2)
    (continuousAt_neckPairConst D.centre x _) hsec).eventually (Metric.ball_mem_nhds _ (half_pos hr))
  refine ⟨max s₁ 1, le_max_right _ _, ?_⟩
  filter_upwards [hsec.eventually h1, hsec.eventually h2, h3, eventually_neckLen hN hx₀ hq h0 (2 * (M + 1 + |s₂|))]
    with z a1 a2 a3 a4
  have a5 : (gl (q z)).toPlumbing.at' x ≠ 0 → M + 1 + |s₂| ≤ neckLen (q z) x / 2 := fun h => by linarith [a4 h]
  refine ⟨fun h => by linarith [a5 h, abs_nonneg s₂], fun p hp hpM => hrO ?_⟩
  have b1 : ‖D.A.neckPairRem (D.secOf (q z).1) x p‖ < r / 2 := a1 p ((le_max_left _ _).trans hp)
  have b2 : ‖wideGlue β M ((gl (q z)).1 (nodeOf x)) (D.A.neckPairRem (D.secOf (q z).1) x)
      (D.A.neckPairRem (D.secOf (q z).1) (partner x)) p‖ < r / 2 := by
    by_cases h : (gl (q z)).1 (nodeOf x) = 0
    · rw [wideGlue, if_pos h]; exact b1
    · have h' := at_ne_zero_iff.2 h
      have c1 := hpM h'
      rw [wideGlue_eq hβ h c1]
      have c2 : ‖D.A.neckPairRem (D.secOf (q z).1) (partner x)
          (glLength ((gl (q z)).1 (nodeOf x)) - p.1, glTwist ((gl (q z)).1 (nodeOf x)) - p.2)‖ < r / 2 :=
        a2 _ (by change s₂ ≤ neckLen (q z) x - p.1; linarith [a5 h', le_abs_self s₂])
      have hw := hβ.mem (p.1 - glLength ((gl (q z)).1 (nodeOf x)) / 2)
      exact mem_ball_zero_iff.1 ((convex_ball (0 : E × E) (r / 2)) (mem_ball_zero_iff.2 b1)
        (mem_ball_zero_iff.2 c2) hw.1 (sub_nonneg.2 hw.2) (add_sub_cancel _ _))
  rw [mem_ball, dist_eq_norm]
  have b3 : ‖D.A.neckPairConst (D.secOf (q z).1) x - D.A.neckPairConst (D.secOf (q x₀).1) x‖ < r / 2 := by
    rw [← dist_eq_norm]; exact a3
  calc _ = ‖(D.A.neckPairConst (D.secOf (q z).1) x - D.A.neckPairConst (D.secOf (q x₀).1) x) + _‖ := by
        congr 1; exact add_sub_right_comm _ _ _
    _ ≤ _ := norm_add_le _ _
    _ < r / 2 + r / 2 := add_lt_add b3 b2
    _ = r := add_halves r

end GoodData

end GWMemoir.General
