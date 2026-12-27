import SFT.Perturbation.SameShapeData
import SFT.Perturbation.InductionOneFloor

/-!
# Compact parts of the core are at bounded depth

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4, D1.7.

Let `X` be a chart, `d` a field of discs near its centre and `C` a compact set of the surface of `X` without punctures and nodal points. In the coordinates of the class `d`, normalized with a large scale `σ`, the points `[y]`, `y ∈ C`, of the members near the centre have depth `< M`; `M` depends on `C` only, not on `σ` and not on the depth `L` of a decomposition.

* `mem_normDiscs_push`: a coordinate on a building `β ≅ Ψ(q)`, moved to the member `Ψ(q)`.
* **`exists_depth_core`**: the bound for one coordinate.
* **`exists_core_shallow`**: for all exact decompositions, the points `[y]` of the pieces lie in `D.shallow M`; `exists_core_shallow_one`: one piece, which is a member of the chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Perturbation

/-- **A coordinate on `β ≅ Ψ(q)`, moved to the member `Ψ(q)`.** -/
theorem mem_normDiscs_push {X : ChartData δ} {d : DiscFam δ} {σ : ℝ} {q : X.Sp 0} {hq : q ∈ X.O} {β : Building H 3 (δ.δ 0).δ} (Ψ : Building.Iso β (X.glued q hq)) {x : β.dom.S} {φ : OpenPartialHomeomorph β.dom.S ℂ} (hφ : β.dom.IsHolChart φ x)
    (hN : CoordAt.ofChart hφ ∈ pullDiscs Ψ (normDiscs X d σ q hq) x) {z : (NodedSurface.sigma X.Y).S} (hx : Ψ.φ.φ x = X.pr q z) :
    ∃ (φ' : OpenPartialHomeomorph (X.glued q hq).dom.S ℂ) (hφ' : (X.glued q hq).dom.IsHolChart φ' (X.pr q z)), CoordAt.ofChart hφ' ∈ normDiscs X d σ q hq (X.pr q z) ∧ φ'.target = φ.target ∧ ∀ w, φ'.symm w = Ψ.φ.φ (φ.symm w) := by
  obtain ⟨h', h2, h3⟩ := hN
  obtain ⟨φ', a1, a2, a3, a4⟩ := hφ.push_iso Ψ.φ
  have a1' : (X.glued q hq).dom.IsHolChart φ' (X.pr q z) := hx ▸ a1
  refine ⟨φ', a1', ?_, a3, a4⟩
  have h3 : ∀ᶠ y in 𝓝 x, φ y = h'.1 (Ψ.φ.φ y) := h3
  have h4 : ∀ᶠ y in 𝓝 (X.pr q z), φ' y = h'.1 y := by
    have t : Tendsto Ψ.φ.symm.φ (𝓝 (X.pr q z)) (𝓝 x) := by
      have : Ψ.φ.symm.φ (X.pr q z) = x := by rw [← hx]; exact Ψ.φ.symm_φ_apply x
      rw [← this]; exact Ψ.φ.symm.φ.continuous.continuousAt
    filter_upwards [t.eventually h3] with y hy
    have e1 : Ψ.φ.φ (Ψ.φ.symm.φ y) = y := Ψ.φ.φ_symm_apply y
    rw [e1] at hy
    exact (congrArg φ' e1).symm.trans ((a2 _).trans hy)
  have key : ∀ x' : (X.glued q hq).dom.S, x' = X.pr q z → ∀ h' : CoordAt (X.glued q hq).dom x', h' ∈ normDiscs X d σ q hq x' → (∀ᶠ y in 𝓝 (X.pr q z), φ' y = h'.1 y) → CoordAt.ofChart a1' ∈ normDiscs X d σ q hq (X.pr q z) := by
    rintro _ rfl h' ⟨b1, b2⟩ h4
    refine ⟨b1.trans (DiscAt.mk_eq.2 ⟨1, one_ne_zero, h4.mono fun y hy => ?_⟩), fun z' hz' h5 => (b2 z' hz' h5).congr' ?_⟩
    · change h'.1 y = 1 * φ' y
      rw [one_mul, hy]
    · have t : Tendsto (X.pr q) (𝓝 z') (𝓝 (X.pr q z)) := by
        rw [← h5]; exact MultiDisks.continuousAt_proj _ (MultiDisks.core_subset_dom (free_mem_core hz' _))
      filter_upwards [nhdsWithin_le_nhds (t.eventually h4)] with y hy
      change ‖h'.1 _‖ / _ = ‖φ' _‖ / _
      rw [hy]
  exact key _ hx h' h2 h4

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- Compact parts of the core are at bounded depth, for one coordinate and all `σ ≥ 0` for which the normalized discs are near multiples of the discs of the chart: `M` depends on `C` only. -/
theorem exists_depth_core_of_ratio {X : ChartData δ} {d : DiscFam δ} {C : Set (NodedSurface.sigma X.Y).S} (hC : Core X C) :
    ∃ M : ℝ, ∀ σ : ℝ, 0 ≤ σ → (∀ᶠ q in 𝓝 X.center, ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), IsRatio X d σ hz q) → ∀ᶠ q in 𝓝 X.center, ∀ (hq : q ∈ X.O) (β : Building H 3 (δ.δ 0).δ) (Ψ : Building.Iso β (X.glued q hq)) (x : β.dom.S) (_ : x ∈ β.data.neg ∪ β.data.pos) (φ : OpenPartialHomeomorph β.dom.S ℂ) (hφ : β.dom.IsHolChart φ x),
      CoordAt.ofChart hφ ∈ pullDiscs Ψ (normDiscs X d σ q hq) x → ball 0 1 ⊆ φ.target → ∀ y ∈ C, Ψ.φ.symm.φ (X.pr q y) ∈ φ.source → ‖φ (Ψ.φ.symm.φ (X.pr q y))‖ < 1 → Real.exp (-2 * Real.pi * M) < ‖φ (Ψ.φ.symm.φ (X.pr q y))‖ := by
  have h0 : X.freePts ⊆ Cᶜ := fun z hz hz' => hC.2 z hz' (.inl (hz.elim (fun h => .inr (.inl h)) fun h => .inl (.inl h)))
  obtain ⟨ℓ, hℓ⟩ := exists_discPart_subset_open X.finite_freePts X.isDiscs_chart hC.1.isClosed.isOpen_compl h0
  refine ⟨ℓ + 1, ?_⟩
  intro σ hσ h1
  have h2 := visible_center hC
  filter_upwards [h1, h2] with q h1 h2 hq β Ψ x hx φ hφ hN ht y hy hs hn
  have hx' := (Ψ.mem_free x).2 hx
  rw [free_glued] at hx'
  obtain ⟨z, hz, hz'⟩ := hx'
  obtain ⟨φ', hφ', a1, a2, a3⟩ := mem_normDiscs_push Ψ hφ hN hz'.symm
  obtain ⟨ζ, b1, b2, b3, -⟩ := h1 z hz hq φ' hφ' a1 (a2 ▸ ht) _ (mem_ball_zero_iff.2 hn)
  rw [a3, φ.left_inv hs, show Ψ.φ.φ (Ψ.φ.symm.φ (X.pr q y)) = X.pr q y from Ψ.φ.φ_symm_apply _] at b2
  obtain ⟨c1, c2⟩ := free_symm_mem hz b1.le
  have hzp : z ∈ X.B.punct ∪ X.Srf.nodalPts := .inl (hz.elim (fun h => .inr (.inl h)) fun h => .inl (.inl h))
  have e : y = (X.𝓕.𝔅.free z hz).symm ζ := by
    refine (ChartData.eq_of_free hq hz ?_ (MultiDisks.core_subset_dom (free_symm_dom (hz := hz) b1.le q)) (h2 hq y hy).1 b2.symm).symm
    rw [BuildingDisks.chart_free hz]
    exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 b1.le)
  have h3 : Real.exp (-2 * Real.pi * ℓ) ≤ ‖ζ‖ := by
    by_contra h
    refine hℓ ⟨z, hz, ?_⟩ hy
    rw [BuildingDisks.chart_free hz, e]
    exact ⟨c1, by rw [c2]; exact not_le.1 h⟩
  have h4 : 1 * ‖ζ‖ ≤ Real.exp σ * ‖ζ‖ := mul_le_mul_of_nonneg_right (Real.one_le_exp hσ) (norm_nonneg _)
  have h5 : Real.exp (-2 * Real.pi * (ℓ + 1)) = Real.exp (-2 * Real.pi * ℓ) * Real.exp (-2 * Real.pi) := by rw [← Real.exp_add]; ring_nf
  have h6 : Real.exp (-2 * Real.pi) < 1 / 2 := by
    have h7 : (2 : ℝ) < Real.exp (2 * Real.pi) := by nlinarith [Real.add_one_le_exp (2 * Real.pi), Real.pi_gt_three]
    rw [neg_mul, Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt two_pos h7
  rw [h5]
  nlinarith [Real.exp_pos (-2 * Real.pi * ℓ)]

/-- **Compact parts of the core are at bounded depth**, for one coordinate: `M` depends on `C` only. -/
theorem exists_depth_core {X : ChartData δ} {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : IsDiscField V d) (hV : X.glued X.center X.center_mem ∈ V) {C : Set (NodedSurface.sigma X.Y).S} (hC : Core X C) :
    ∃ M : ℝ, ∀ᶠ σ : ℝ in atTop, ∀ᶠ q in 𝓝 X.center, ∀ (hq : q ∈ X.O) (β : Building H 3 (δ.δ 0).δ) (Ψ : Building.Iso β (X.glued q hq)) (x : β.dom.S) (_ : x ∈ β.data.neg ∪ β.data.pos) (φ : OpenPartialHomeomorph β.dom.S ℂ) (hφ : β.dom.IsHolChart φ x),
      CoordAt.ofChart hφ ∈ pullDiscs Ψ (normDiscs X d σ q hq) x → ball 0 1 ⊆ φ.target → ∀ y ∈ C, Ψ.φ.symm.φ (X.pr q y) ∈ φ.source → ‖φ (Ψ.φ.symm.φ (X.pr q y))‖ < 1 → Real.exp (-2 * Real.pi * M) < ‖φ (Ψ.φ.symm.φ (X.pr q y))‖ := by
  obtain ⟨M, h⟩ := exists_depth_core_of_ratio (d := d) hC
  exact ⟨M, by filter_upwards [eventually_isRatio X hd hV, eventually_ge_atTop 0] with σ h1 hσ using h σ hσ h1⟩

end Perturbation

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- The points `[y]`, `y ∈ C`, of a piece have depth `< M` in all exact decompositions, for all `σ ≥ 0` for which the normalized discs are near multiples of the discs of the chart; `M` depends on `C` only. -/
theorem exists_core_shallow_of_ratio {X : ChartData δ} {d : DiscFam δ} {C : Set (NodedSurface.sigma X.Y).S} (hC : Core X C) :
    ∃ M : ℝ, ∀ σ : ℝ, 0 ≤ σ → (∀ᶠ q in 𝓝 X.center, ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), IsRatio X d σ hz q) → ∀ᶠ q in 𝓝 X.center, ∀ (hq : q ∈ X.O) {K : Type} {ρ : EndStraightening H} {L : ℝ} {db : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L db β α) (N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)),
      D.IsExact N → ∀ (b : K) (Ψ : Building.Iso (β b) (X.glued q hq)), (∀ x, N b x ⊆ pullDiscs Ψ (normDiscs X d σ q hq) x) → ∀ y ∈ C, (⟨b, Ψ.φ.symm.φ (X.pr q y)⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := by
  obtain ⟨M, h⟩ := exists_depth_core_of_ratio (d := d) hC
  refine ⟨M, fun σ hσ hr => (h σ hσ hr).mono fun q h hq K ρ L db β α D N hD b Ψ hN y hy e he hp => ?_⟩
  obtain ⟨b', x⟩ := e
  obtain ⟨y', h1, h2, h3⟩ := exists_of_mem_endDiscs hp
  obtain rfl : b = b' := congrArg Sigma.fst h1
  obtain rfl := eq_of_heq (Sigma.mk.inj h1).2
  obtain ⟨hφ, h4⟩ := hD.coord _ he
  have h5 := h hq (β b) Ψ x he _ hφ (hN _ h4) (fun w hw => mem_target_of_isDiscs D.discs he (mem_ball_zero_iff.1 hw)) y hy h2 h3
  exact h5.trans_eq (congrArg norm (endDiscs_h D.φ ⟨b, x⟩ _)).symm

/-- **The points `[y]`, `y ∈ C`, of a piece have depth `< M`** in all exact decompositions with a piece `β_b ≅ Ψ(q)`, `q` near the centre: `M` does not depend on `σ` and `L`, the neighbourhood does not depend on `L`. -/
theorem exists_core_shallow {X : ChartData δ} {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : IsDiscField V d) (hV : X.glued X.center X.center_mem ∈ V) {C : Set (NodedSurface.sigma X.Y).S} (hC : Core X C) :
    ∃ M : ℝ, ∀ᶠ σ : ℝ in atTop, ∀ᶠ q in 𝓝 X.center, ∀ (hq : q ∈ X.O) {K : Type} {ρ : EndStraightening H} {L : ℝ} {db : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L db β α) (N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)),
      D.IsExact N → ∀ (b : K) (Ψ : Building.Iso (β b) (X.glued q hq)), (∀ x, N b x ⊆ pullDiscs Ψ (normDiscs X d σ q hq) x) → ∀ y ∈ C, (⟨b, Ψ.φ.symm.φ (X.pr q y)⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := by
  obtain ⟨M, h⟩ := exists_core_shallow_of_ratio (d := d) hC
  exact ⟨M, by filter_upwards [eventually_isRatio X hd hV, eventually_ge_atTop 0] with σ h1 hσ using h σ hσ h1⟩

/-- The same for one piece, which is a member of the chart: the points are in `S.shallow (L + 4)` for large `L`. -/
theorem exists_core_shallow_one {X : ChartData δ} {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : IsDiscField V d) (hV : X.glued X.center X.center_mem ∈ V) {C : Set (NodedSurface.sigma X.Y).S} (hC : Core X C) :
    ∃ M : ℝ, ∀ᶠ σ : ℝ in atTop, ∀ᶠ q in 𝓝 X.center, ∀ (hq : q ∈ X.O) {ρ : EndStraightening H} {L : ℝ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L (fun _ : Unit => d) (fun _ => X.glued q hq) α), D.IsExact (fun _ => normDiscs X d σ q hq) →
      ∀ y ∈ C, (⟨(), X.pr q y⟩ : Σ _ : Unit, (X.glued q hq).dom.S) ∈ D.shallow M := by
  obtain ⟨M, h⟩ := exists_core_shallow hd hV hC
  exact ⟨M, h.mono fun σ h => h.mono fun q h hq ρ L α D hD y hy => h hq D _ hD () (Building.Iso.refl _) (fun x h' hh => ⟨h', hh, Eventually.of_forall fun _ => rfl⟩) y hy⟩

end SFT
