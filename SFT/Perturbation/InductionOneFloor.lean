import SFT.Perturbation.InductionBlindCompare
import SFT.Perturbation.CollarExistsInput
import SFT.Perturbation.DecompositionDepth
import SFT.Perturbation.DecompositionRatio
import SFT.Perturbation.DecompositionNested

/-!
# The collar formula at a building with one floor

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4, D1.7, D1.8.

Let `X` be a chart whose centre has one floor and no trivial cylinders, and let `Λ` satisfy the condition (EB) at the centre. The members of `X` are decomposed into one piece: the same building, straightened at the depth `L` at its free punctures (`HasStraightMembers`). Then `Λ` has the same value at a member and at its straightened member: `Λ` does not see the ends.

* `Decomposition.isCollarValue_of_same`: the value for one piece, if `Θ` is the inverse of an isomorphism `e` of the surfaces.
* `exists_deep_of_notMem_core`: the points off the core at the depth `L` are at depth `> ℓ` in the discs of the chart, for large `L`.
* **`EndBlind.exists_oneFloor`**: the straightened members have the collar value `Λ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. One piece -/

section One

variable [HasProperEmbedding E Q] {ρ : EndStraightening H} {L : ℝ} {d : DiscFam δ} {α β : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L (fun _ : Unit => d) (fun _ => β) α) (e : α.dom.Iso β.dom)

/-- **The value for one piece.** Let `Θ ∘ e = id`, and let `Λ` have the same value at forms on `α` and `β` which correspond to each other under `e`. If the forms on `α` with `Λ > 0` vanish at the points which come from the complement of the core, and correspond to forms on `β`, then `Λ` satisfies the collar formula. -/
theorem Decomposition.isCollarValue_of_same (hΘ : ∀ ζ, D.Θ ⟨(), e.φ ζ⟩ = ζ) {Λ : FormSpace δ → ℚ≥0} (h1 : ∀ (η : α.Forms) (η' : β.Forms), (∀ ζ v, η'.eval (e.φ ζ) (e.D ζ v) = η.eval ζ v) → Λ (formClass α η) = Λ (formClass β η'))
    (h2 : ∀ η : α.Forms, 0 < Λ (formClass α η) → (∀ ζ, e.φ ζ ∉ D.core () → ∀ v, η.eval ζ v = 0) ∧ ∃ η' : β.Forms, ∀ ζ v, η'.eval (e.φ ζ) (e.D ζ v) = η.eval ζ v) (η : α.Forms) : D.IsCollarValue (fun _ => Λ) η (Λ (formClass α η)) := by
  have t0 : (fun y => D.Θ ⟨(), y⟩) = e.symm.φ := funext fun y => by
    have := hΘ (e.symm.φ y)
    rwa [show e.φ (e.symm.φ y) = y from e.symm.symm_φ_apply y] at this
  have t1 : ∀ y, D.Θ ⟨(), y⟩ = e.symm.φ y := fun y => congrFun t0 y
  have t2 : ∀ y v, tm β.dom α.dom (fun y => D.Θ ⟨(), y⟩) y v = e.symm.D y v := fun y v => by rw [t0]; rfl
  have t3 : ∀ y, e.φ (e.symm.φ y) = y := fun y => e.symm.symm_φ_apply y
  have t4 : ∀ y v, e.D (e.symm.φ y) (e.symm.D y v) = v := fun y v => e.symm.D_symm_apply y v
  constructor
  · intro eb heb
    rw [Fintype.prod_unique]
    refine h1 η (eb ()) fun ζ v => ?_
    by_cases hζ : e.φ ζ ∈ D.core ()
    · rw [heb.core () _ hζ, t2, t1, show e.symm.φ (e.φ ζ) = ζ from e.symm_φ_apply ζ, show e.symm.D (e.φ ζ) (e.D ζ v) = v from e.D_symm_apply ζ v]
    · rw [heb.zero () _ hζ, heb.off ζ fun b y hy h => hζ (by rw [← h, t1, t3]; exact hy)]
  · intro hno
    by_contra hne
    obtain ⟨h3, η', h4⟩ := h2 η (pos_iff_ne_zero.2 hne)
    refine hno ⟨fun _ => η', fun _ y _ v => ?_, fun _ y hy v => ?_, fun x hx v => h3 x (fun h => hx () _ h (hΘ x)) v⟩
    · rw [t2, t1, ← h4, t3, t4]
    · have h5 := h4 (e.symm.φ y) (e.symm.D y v)
      rw [t3, t4] at h5
      rw [h5]
      exact h3 _ (by rw [t3]; exact hy) _

end One

/-! ## 2. The depth in the discs of the chart -/

section Deep

variable {X : ChartData δ} {ρ : EndStraightening H} {d : DiscFam δ} {V : Set (Building H 3 (δ.δ 0).δ)}

/-- **The points off the core are at large depth in the discs of the chart**: for all large scales `σ`, every `ℓ` and all large `L`, for `q` in a neighbourhood of the centre which does not depend on `L`, and all exact decompositions of one piece `β = Ψ(q)` with normalized coordinates. -/
theorem exists_deep_of_notMem_core (hd : IsDiscField V d) (hV : X.glued X.center X.center_mem ∈ V) : ∀ᶠ σ : ℝ in atTop, ∃ N ∈ 𝓝 X.center, ∀ ℓ : ℝ, ∀ᶠ L : ℝ in atTop, ∀ q ∈ N, ∀ (hq : q ∈ X.O) (α : Building H 3 (δ.δ 0).δ)
    (D : Decomposition ρ L (fun _ : Unit => d) (fun _ => X.glued q hq) α), D.IsExact (fun _ => normDiscs X d σ q hq) → ∀ y ∉ D.core (), ∃ s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1), s ∈ discPart X.𝓕.𝔅.chart X.freePts ℓ ∧ X.pr q s = y ∧ s ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar q.1) := by
  have hf : X.freePts.Finite := X.finite_freePts
  have := hf.to_subtype
  choose ρ₀ h0 h1 using fun z : X.freePts => exists_normRadius (hd.form X hV z.1 z.2)
  have hσ : ∀ᶠ σ : ℝ in atTop, ∀ z : X.freePts, 2 ≤ Real.exp σ * (ρ₀ z / 2) := eventually_all.2 fun z => (Real.tendsto_exp_atTop.atTop_mul_const (half_pos (h0 z))).eventually_ge_atTop 2
  filter_upwards [hσ] with σ hσ
  refine ⟨_, eventually_all.2 h1, fun ℓ => ?_⟩
  have hL : ∀ᶠ L : ℝ in atTop, 2 * Real.exp (-2 * Real.pi * L) < Real.exp σ * Real.exp (-2 * Real.pi * ℓ) := by
    have h5 : Tendsto (fun ℓ : ℝ => 2 * Real.exp (-2 * Real.pi * ℓ)) atTop (𝓝 (2 * 0)) := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))).const_mul 2
    exact h5.eventually (gt_mem_nhds (by rw [mul_zero]; positivity))
  filter_upwards [hL] with L hL q hq1 hq α D hD y hy
  simp only [Decomposition.core, mem_ofPred_eq, not_forall, not_le] at hy
  obtain ⟨⟨u, x⟩, hx, hxD, hxL⟩ := hy
  have hx' : x ∈ (X.glued q hq).data.neg ∪ (X.glued q hq).data.pos := hx
  rw [free_glued] at hx'
  obtain ⟨z, hz, rfl⟩ := hx'
  obtain ⟨hφ, hN⟩ := hD.coord _ hx
  obtain ⟨hy1, hy2⟩ := mem_endDiscs.1 hxD
  rw [endDiscs_h D.φ ⟨u, X.pr q z⟩ y] at hxL
  obtain ⟨ζ, z1, z2, z3, z4, -⟩ := hq1 ⟨z, hz⟩ hq (ρ₀ ⟨z, hz⟩ / 2) (half_lt_self (h0 _)) σ (hσ _) _ hφ hN (fun w hw => mem_target_of_isDiscs D.discs hx (mem_ball_zero_iff.1 hw)) _ (mem_ball_zero_iff.2 hy2)
  rw [(D.φ ⟨u, X.pr q z⟩).left_inv hy1] at z3
  have ht : ζ ∈ (X.𝓕.𝔅.free z hz).target := X.𝓕.𝔅.free_target z hz (mem_closedBall_zero_iff.2 z2.le)
  have hc := free_symm_dom (hz := hz) z2.le q
  refine ⟨_, MultiDisks.core_subset_dom hc, ⟨z, hz, ?_⟩, z3.symm, hc⟩
  rw [BuildingDisks.chart_free hz]
  refine ⟨(X.𝓕.𝔅.free z hz).map_target ht, ?_⟩
  rw [(X.𝓕.𝔅.free z hz).right_inv ht]
  have h6 : Real.exp σ * ‖ζ‖ < Real.exp σ * Real.exp (-2 * Real.pi * ℓ) := z4.trans_lt ((mul_lt_mul_of_pos_left hxL two_pos).trans hL)
  exact lt_of_mul_lt_mul_left h6 (Real.exp_pos σ).le

end Deep

/-! ## 3. The formula -/

section Main

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- **The collar formula at a building with one floor** (one piece). Let `X` be a full chart whose centre has one floor and no trivial cylinders, `d` a field of discs near the centre, and let `Λ` satisfy (EB) near the centre. For all large `σ`, all `ℓ`, all neighbourhoods `U` of the centre and all large `L`: every member `Ψ(q)`, `q` near the centre, has an exact decomposition into one piece `Ψ(q')`, `q' ∈ U`, with the same domain,
which agrees with `Ψ(q)` up to the depth `ℓ`, and `Λ(e) = Λ(e')` for the form `e'` on `Ψ(q')` which belongs to a form `e` supported in the core; `Λ(e) = 0` for the other forms. The straightened members are the input `HasStraightMembers`. -/
theorem EndBlind.exists_oneFloor {R : CRRep δ} {D : ClassData δ} {K : Type} [DataKeys δ K] {a : K} (h : EndBlind R D a) {X : ChartData δ} (hX : X.IsFull) (hp : buildingClass δ (X.glued X.center X.center_mem) ∈ D.U) (hpl : (X.glued X.center X.center_mem).IsPlain) {d : DiscFam δ} {V : Set (Building H 3 (δ.δ 0).δ)}
    (hd : IsDiscField V d) (hV : X.glued X.center X.center_mem ∈ V) (hM : HasStraightMembers X d) :
    ∀ᶠ σ in atTop, ∀ (ℓ : ℝ), ∀ U ∈ 𝓝 X.center, ∀ᶠ L in atTop, ∀ᶠ q in 𝓝 X.center, ∀ hq : q ∈ X.O, ∃ (q' : X.Sp 0) (hq' : q' ∈ X.O), q' ∈ U ∧ AgreesToDepth X.𝓕.𝔅.chart ℓ ⟨q, hq⟩ ⟨q', hq'⟩ ∧
      ∃ D' : Decomposition stdRho L (fun _ : Unit => d) (fun _ => X.glued q' hq') (X.glued q hq), D'.IsExact (fun _ => normDiscs X d σ q' hq') ∧ (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q'.1), D'.Θ ⟨(), X.pr q' y⟩ = X.pr q y) ∧
        ∀ e : (X.glued q hq).Forms, D'.IsCollarValue (fun _ => D.Λ) e (D.Λ (formClass (X.glued q hq) e)) := by
  obtain ⟨ℓ₁, N, hN, hs⟩ := h.exists_sameValues hX hp
  filter_upwards [hM V hd hV hpl, exists_deep_of_notMem_core (ρ := stdRho) hd hV] with σ h1 h2 ℓ U hU
  obtain ⟨N', hN', h2⟩ := h2
  let ℓ₂ := max (max ℓ ℓ₁) 0
  have hl : ℓ ≤ ℓ₂ := (le_max_left _ _).trans (le_max_left _ _)
  have hl₁ : ℓ₁ ≤ ℓ₂ := (le_max_right _ _).trans (le_max_left _ _)
  filter_upwards [h1 ℓ₂ (U ∩ (N ∩ N')) (inter_mem hU (inter_mem hN hN')), h2 ℓ₂] with L h3 h4
  filter_upwards [h3, hN] with q h3 hqN hq
  obtain ⟨q', hq', ⟨u1, u2, u3⟩, ha, D', hD', hΘ⟩ := h3 hq
  refine ⟨q', hq', u1, ha.anti hl, D', hD', hΘ, ?_⟩
  have hv := hs ⟨q, hq⟩ ⟨q', hq'⟩ hqN u2 (ha.anti hl₁)
  obtain ⟨hdom, e, he, -⟩ := id ha
  have hdom : MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1) = MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q'.1) := hdom
  have hinv : ∀ ζ, D'.Θ ⟨(), e.φ ζ⟩ = ζ := fun ζ => by
    obtain ⟨y, hy, rfl⟩ := exists_pr q ζ
    rw [he y hy]; exact hΘ y (hdom ▸ hy)
  refine D'.isCollarValue_of_same e hinv (fun η η' h5 => hv.same η.down η'.down (sameForm_of (z := ⟨q, hq⟩) (z' := ⟨q', hq'⟩) he h5)) fun η hη => ?_
  obtain ⟨h5, η', h6⟩ := hv.vanish η.down hη
  refine ⟨fun ζ hζ v => ?_, Building.Forms.up _ η', h6 e he⟩
  obtain ⟨s, s1, s2, s3, -⟩ := h4 q' u3 hq' _ D' hD' _ hζ
  have s4 : X.pr q s = ζ := (hΘ s s1).symm.trans ((congrArg (fun y => D'.Θ ⟨(), y⟩) s3).trans (hinv ζ))
  have h7 : ζ ∈ ChartData.deep q (discPart X.𝓕.𝔅.chart X.freePts ℓ₁) := fun y hy e1 => by
    obtain ⟨z, hz, s5⟩ := s2
    have hzp : z ∈ X.B.punct ∪ X.Srf.nodalPts := .inl (hz.elim (fun h => .inr (.inl h)) fun h => .inl (.inl h))
    obtain rfl : s = y := ChartData.eq_of_free hq hz (discPart_subset_disc hzp (le_max_right _ _) s5) (hdom ▸ s1) hy (s4.trans e1.symm)
    exact discPart_anti _ _ hl₁ ⟨z, hz, s5⟩
  exact (congrArg (fun A : E2 →L[ℝ] ℝ × E => A v) (h5 ζ h7) : _)

end Main

end SFT
