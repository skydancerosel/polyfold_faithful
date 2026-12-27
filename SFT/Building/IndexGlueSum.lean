import SFT.Building.IndexGlueWind

/-!
# The winding numbers of a function on a punctured closed surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 and Lecture 8; preparation for the first Chern number of a glued building.

* `ptSys P`: the finite set `P` as a set of punctures.
* **`wind_sum`**: let `d` be a smooth function without zeros on `S ∖ P`, `S` a closed surface and `P` finite. The sum of the winding numbers of `d` around the points of `P` is `0`. The proof uses
  that the first Chern number of the trivial line bundle does not depend on the frame (`GlobalFrame.chern_eq`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SFT.Fredholm
open SFT.EndSystem.EndBundle SFT.Global

noncomputable section

namespace SFT.Glue

local notation "S¹" => AddCircle (1 : ℝ)

variable {X : NodedSurface}

/-- **The finite set `P` as a set of punctures.** -/
def ptSys (P : Set X.S) (hP : P.Finite) : EndSystem X where
  Γ := P
  D := ∅
  finite := hP
  sub := empty_subset _
  disj _ h := absurd h (notMem_empty _)
  w m _ := 2 * Real.pi * (1 - 1 / (m + 2))
  pos _ := by have := Real.pi_pos; norm_num; positivity
  mono _ m m' h := by
    have h1 : (m : ℝ) < m' := by exact_mod_cast h
    have h2 : 1 / ((m' : ℝ) + 2) < 1 / ((m : ℝ) + 2) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have := Real.two_pi_pos
    beta_reduce
    nlinarith
  lt m _ := by
    have h2 : 0 < 1 / ((m : ℝ) + 2) := by positivity
    have := Real.two_pi_pos
    nlinarith

lemma ptSys_pts (P : Set X.S) (hP : P.Finite) : (ptSys P hP).pts = P := by
  ext x
  refine ⟨fun h => h.resolve_right fun ⟨p, hp, _⟩ => absurd hp (notMem_empty _), Or.inl⟩

/-- The polar coordinates are continuous where they are defined. -/
lemma continuousAt_polar {φ : OpenPartialHomeomorph X.S ℂ} {p : ℝ × ℝ} (h : expPolar p ∈ φ.target) : ContinuousAt (X.polar φ) p :=
  ContinuousAt.comp (g := φ.symm) (φ.continuousAt_symm h) (by unfold expPolar; fun_prop)

lemma cdet_mul (c : ℂ) : cdet (ContinuousLinearMap.mul ℝ ℂ c) = c := by
  rw [cdet, LinearMap.det_ring, clp_apply (fun v => mul_left_comm _ _ _)]
  exact mul_one c

/-- **The curves around a point.** A function which is continuous and without zeros on the image of `{s ≥ s₀}` has the same winding number on all the circles. -/
lemma wind_circles {φ : OpenPartialHomeomorph X.S ℂ} {d : X.S → ℂ} {s₀ : ℝ} (ht : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ φ.target)
    (hd : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt d (X.polar φ p) ∧ d (X.polar φ p) ≠ 0) {s s' : ℝ} (hs : s₀ ≤ s) (hs' : s₀ ≤ s') {k : ℤ} (h : Wind (fun t => d (X.polar φ (s, t))) k) :
    Wind (fun t => d (X.polar φ (s', t))) k :=
  Wind.homotopyOn (S := Ici s₀) (H := fun p => d (X.polar φ p)) isPreconnected_Ici
    (fun p hp => (ContinuousAt.comp (g := d) (hd p hp.1).1 (continuousAt_polar (ht p hp.1))).continuousWithinAt) (fun s hs t => (hd (s, t) hs).2)
    (fun s _ t => congrArg d (X.polar_add_one φ s t)) hs hs' h

/-- The multiplication with `c`. -/
abbrev mc (c : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c

lemma mc_isCL (c : ℂ) : IsCL (mc c) := fun _ => mul_left_comm _ _ _

/-- **The sum of the winding numbers is `0`.** -/
theorem wind_sum [Nonempty X.S] {P : Set X.S} (hP : P.Finite) {φ : P → OpenPartialHomeomorph X.S ℂ} (hφ : ∀ z, X.IsHolChart (φ z) z.1) {d : X.S → ℂ}
    (hd : ∀ y ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ d y ∧ d y ≠ 0) {k : P → ℤ} (hk : ∀ z, ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → Wind (fun t => d (X.polar (φ z) (s, t))) (k z)) [Fintype P] :
    ∑ z, k z = 0 := by
  classical
  let W : EndSystem X := ptSys P hP
  have hW : W.pts = P := ptSys_pts P hP
  let J₁ := stdCS 1
  have hdim : finrank ℝ (GWMemoir.StdE 1) = 2 * finrank ℂ ℂ := by rw [GWMemoir.finrank_stdE, finrank_self]
  obtain ⟨e, he⟩ := exists_cx_equiv ℂ J₁.J J₁.sq hdim
  let K : X.S → ℂ →L[ℝ] ℂ := (triv W ℂ).K
  have hKv : ∀ y v, K y v = Complex.I • v := fun _ _ => rfl
  let G₀ : X.S → ℂ →L[ℝ] ℂ := fun y => mc (d y)
  have hG₀ : IsFr K Pᶜ G₀ := ⟨hP.isClosed.isOpen_compl, fun y hy => (ContinuousLinearMap.mul ℝ ℂ).contDiff.contDiffAt.contMDiffAt.comp y (hd y hy).1,
    fun y _ v => (mc_isCL (d y) v).symm, fun y hy v w h => mul_left_cancel₀ (hd y hy).2 h⟩
  let Λ : X.S → ℂ →L[ℝ] ℂ := fun _ => ContinuousLinearMap.id ℝ ℂ
  have hΛ : ∀ O : Set X.S, IsOpen O → IsFr K O Λ := fun O hO => ⟨hO, fun _ _ => contMDiffAt_const, fun _ _ _ => rfl, fun _ _ => injective_id⟩
  have hcl : ∀ G : X.S → ℂ →L[ℝ] ℂ, IsFr K Pᶜ G → ∀ y ∉ P, IsCL (G y) := fun G hG y hy v => (hG.cplx y hy v).symm
  have step : ∀ T : Finset P, ∃ G : X.S → ℂ →L[ℝ] ℂ, IsFr K Pᶜ G ∧ (∀ z ∉ T, G =ᶠ[𝓝 z.1] G₀) ∧ ∀ z ∈ T, ∃ β : UnitaryLoop J₁, β.IsSmooth ∧ maslov (spLoop β) = k z ∧
      ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → G (X.polar (φ z) p) = cj e (β.U (p.2 : S¹)) := fun T => by
    induction T using Finset.induction_on with
    | empty => exact ⟨G₀, hG₀, fun _ _ => EventuallyEq.rfl, fun z hz => absurd hz (Finset.notMem_empty z)⟩
    | insert z T hzT ih =>
      obtain ⟨G, a1, a2, a3⟩ := ih
      have hPz : (P \ {z.1})ᶜ ∈ 𝓝 z.1 := (hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      obtain ⟨s₁, h1⟩ := (hφ z).exists_polar_mem (inter_mem (nhdsWithin_le_nhds (inter_mem hPz (a2 z hzT))) self_mem_nhdsWithin)
      obtain ⟨s₂, h2⟩ := hk z
      let s₀ := max s₁ s₂
      have hr : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ (φ z).target ∧ X.polar (φ z) p ∉ P ∧ G (X.polar (φ z) p) = G₀ (X.polar (φ z) p) := fun p hp => by
        obtain ⟨b1, ⟨b2, b3⟩, b4⟩ := h1 p ((le_max_left _ _).trans hp)
        exact ⟨b1, fun h => b2 ⟨h, b4⟩, b3⟩
      let O : Set X.S := (φ z).source ∩ φ z ⁻¹' ball 0 (Real.exp (-2 * Real.pi * s₀)) ∩ (P \ {z.1})ᶜ
      have hOo : IsOpen O := ((φ z).isOpen_inter_preimage isOpen_ball).inter (hP.subset sdiff_subset).isClosed.isOpen_compl
      have hzO : z.1 ∈ O := ⟨⟨(hφ z).1, by rw [mem_preimage, (hφ z).2.1]; exact mem_ball_self (Real.exp_pos _)⟩, fun h => h.2 rfl⟩
      obtain ⟨D, -, -, h3⟩ := exists_surgery (hφ z) hOo hzO (hΛ (O \ {z.1}) (hOo.sdiff isClosed_singleton)) (fun y _ v => ⟨K y v, rfl⟩) e he
      obtain ⟨G', β, b1, b2, b3, s₃, b4⟩ := h3 Pᶜ G (by rw [compl_compl]; exact hP.countable) a1
      have c1 : IsFr K Pᶜ G' := b2.mono a1.isOpen fun y hy => ⟨Or.inl hy, fun h => hy (by rw [show y = z.1 from h]; exact z.2)⟩
      have b4' : ∀ p : ℝ × ℝ, s₃ ≤ p.1 → G' (X.polar (φ z) p) = cj e (β.U (p.2 : S¹)) := fun p hp => (b4 p hp).trans (ContinuousLinearMap.id_comp _)
      refine ⟨G', c1, fun x hx => ?_, fun x hx => ?_⟩
      · rw [Finset.mem_insert, not_or] at hx
        exact (b3 x.1 fun h => h.2 ⟨x.2, fun h' => hx.1 (Subtype.ext h')⟩).trans (a2 x hx.2)
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · refine ⟨β, b1, ?_, s₃, b4'⟩
          have hc : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt (fun y => cdet (G' y)) (X.polar (φ x) p) ∧ cdet (G' (X.polar (φ x) p)) ≠ 0 := fun p hp =>
            ⟨ContinuousAt.comp (g := cdet) contDiff_cdet.continuous.continuousAt (c1.smooth _ (hr p hp).2.1).continuousAt, cdet_ne_zero (hcl G' c1 _ (hr p hp).2.1) (c1.inj _ (hr p hp).2.1)⟩
          have w1 : Wind (fun t => cdet (G' (X.polar (φ x) (s₀, t)))) (k x) := (h2 s₀ (le_max_right _ _)).congr fun t => by
            have hn : X.polar (φ x) (s₀, t) ∉ O := fun h => by
              have h5 := h.1.2
              rw [mem_preimage, show φ x (X.polar (φ x) (s₀, t)) = expPolar (s₀, t) from (φ x).right_inv (hr (s₀, t) le_rfl).1, mem_ball_zero_iff, GWMemoir.norm_expPolar] at h5
              exact lt_irrefl _ h5
            rw [(b3 _ hn).self_of_nhds, (hr (s₀, t) le_rfl).2.2]
            exact (cdet_mul _).symm
          have w2 := wind_circles (d := fun y => cdet (G' y)) (fun p hp => (hr p hp).1) hc le_rfl (le_max_left s₀ s₃) w1
          exact (wind_unitary he β).unique (w2.congr fun t => by rw [b4' (max s₀ s₃, t) (le_max_right _ _)])
        · obtain ⟨β', c2, c3, s₄, c4⟩ := a3 x hx
          have hne : x.1 ≠ z.1 := fun h => hzT (by rw [← Subtype.ext h]; exact hx)
          obtain ⟨s₅, c5⟩ := (hφ x).exists_polar_nhds (b3 x.1 fun h => h.2 ⟨x.2, hne⟩)
          exact ⟨β', c2, c3, max s₄ s₅, fun p hp => by
            rw [(c5 p ((le_max_right _ _).trans hp)).2]; exact c4 p ((le_max_left _ _).trans hp)⟩
  obtain ⟨G, g1, -, g3⟩ := step Finset.univ
  choose β hβ hm hs using fun z => g3 z (Finset.mem_univ z)
  let T : TrivEnds W ℂ := ⟨fun _ => GWMemoir.StdE 1, φ, hφ, fun _ => J₁, fun _ => e, fun _ => he⟩
  let L : X.S → ℂ →L[ℝ] ℂ := fun y => lInv (G y) (K y)
  have hK : ∀ y, IsCxMap ℂ (K y) := fun y => by
    refine ⟨fun v => ?_, ?_⟩
    · rw [hKv, hKv, hKv, smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul]
    · rw [← finrank_real_of_complex, LinearMap.range_eq_top.2, finrank_top]
      exact fun v => ⟨-(Complex.I • v), by
        change Complex.I • -(Complex.I • v) = v
        rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]⟩
  have inv : ∀ y ∉ P, ∀ v, L y (G y v) = v := fun y hy v => lInv_left (g1.inj y hy) (g1.cplx y hy) v
  have proj : ∀ y ∉ P, ∀ v, G y (L y v) = v := fun y hy v => by
    rw [show G y (L y v) = -K y (K y v) from lInv_right (hK y) (g1.inj y hy) (g1.cplx y hy) v, hKv, hKv, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hoff : ∀ z : P, ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → X.polar (φ z) p ∉ P := fun z => by
    obtain ⟨s, h⟩ := (hφ z).exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) z.1)
    exact ⟨s, fun p hp h' => (h p hp).2 (by rw [hW]; exact h')⟩
  have dL : ∀ z : P, ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → L (X.polar (φ z) p) = cj e ((β z).inv.U (p.2 : S¹)) := fun z => by
    obtain ⟨s, h1⟩ := hs z
    obtain ⟨s', h2⟩ := hoff z
    refine ⟨max s s', fun p hp => ContinuousLinearMap.ext fun v => g1.inj _ (h2 p ((le_max_right _ _).trans hp)) ?_⟩
    rw [proj _ (h2 p ((le_max_right _ _).trans hp)), h1 p ((le_max_left _ _).trans hp), cj_apply, cj_apply, e.symm_apply_apply, (β z).apply_inv, e.apply_symm_apply]
  have bd : ∀ (γ : UnitaryLoop J₁), γ.IsSmooth → BddEnd fun p : ℝ × ℝ => cj e (γ.U (p.2 : S¹)) := fun γ hγ =>
    bddEnd_loop (w := fun t : ℝ => cj e (γ.U (t : S¹))) ((contDiff_cj e).comp hγ) fun t => by rw [AddCircle.coe_add_period]
  have hn : ∀ {y}, y ∉ W.pts → y ∉ P := fun h h' => h (by rw [hW]; exact h')
  let 𝒢 : GlobalFrame ℂ T.frames :=
    { G := G
      L := L
      G_coeff := EndSystem.isCoeff_iff_exists.2 ⟨fun y hy => g1.smooth y (hn hy), fun x hx => by
        rw [hW] at hx
        obtain ⟨s, h1⟩ := hs ⟨x, hx⟩
        exact ⟨_, hφ ⟨x, hx⟩, (bd _ (hβ ⟨x, hx⟩)).congr (s₁ := s) fun p hp => (h1 p hp).symm⟩⟩
      L_coeff := EndSystem.isCoeff_iff_exists.2 ⟨fun y hy => ((contDiffAt_lft (g1.inj y (hn hy))).1.contMDiffAt.comp y (g1.smooth y (hn hy))).clm_comp (contMDiffAt_const (c := -(K y ∘L K y))), fun x hx => by
        rw [hW] at hx
        obtain ⟨s, h1⟩ := dL ⟨x, hx⟩
        exact ⟨_, hφ ⟨x, hx⟩, (bd _ (hβ ⟨x, hx⟩).inv).congr (s₁ := s) fun p hp => (h1 p hp).symm⟩⟩
      inv := fun y hy => inv y (hn hy)
      proj := fun y hy => proj y (hn hy)
      cplx := fun y hy => g1.cplx y (hn hy)
      lim_G := fun x hx h => absurd (by rw [hW] at hx; exact hx) h
      lim_L := fun x hx h => absurd (by rw [hW] at hx; exact hx) h
      pair_G := fun _ _ h => absurd h (notMem_empty _)
      pair_L := fun _ _ h => absurd h (notMem_empty _)
      e := T.e
      e_cplx := T.cplx
      β := β
      smooth_β := hβ
      lim := fun x k m => by
        obtain ⟨s, h1⟩ := hs x
        refine (EndSystem.EndBundle.end_zero (W.w_pos m x.1).le).congr (s₁ := s) fun p hp => (sub_eq_zero.2 (ContinuousLinearMap.ext fun v => ?_)).symm
        have h2 : G (X.polar (φ x) p) (e v) = e ((β x).U (p.2 : S¹) v) := (congrArg (fun M : ℂ →L[ℝ] ℂ => M (e v)) (h1 p hp)).trans (congrArg (fun w => e ((β x).U (p.2 : S¹) w)) (e.symm_apply_apply v))
        exact (congrArg e.symm h2).trans (e.symm_apply_apply _) }
  let i₀ : Fintype W.Γ := W.finite.fintype
  have h1 := GlobalFrame.chern_eq (isMatched_triv W ℂ) (isZeroOrder_zero (triv W ℂ)) 𝒢 T.globalFrame
  rw [T.chern_globalFrame, GlobalFrame.chern, neg_eq_zero] at h1
  have h2 : ∑ x : W.Γ, maslov (spLoop (𝒢.β x)) = ∑ z : P, k z := by
    exact @Fintype.sum_equiv W.Γ P ℤ i₀ _ _ (Equiv.refl P) _ _ fun z => hm z
  exact h2.symm.trans h1

end SFT.Glue
