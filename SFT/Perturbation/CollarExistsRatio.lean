import SFT.Perturbation.CollarExistsInput
import SFT.Perturbation.DecompositionRatioChange
import SFT.Perturbation.EndBlindCutoffChart

/-!
# Coordinates at the free punctures of a member and of a member with the same core

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4.

* `exists_reads_same`: a field of discs has the same coordinates at two members of a chart which agree up to a large depth.
* **`exists_coord_ratio`**: the ratio of the normalized coordinates at a free puncture, for a member `q'` of a chart `X'` with the scale `σ'` and a member `q''` of a chart `X` with the scale `σ`, where `q''` agrees with the image of `q'` up to a large depth: it is a constant `κ`, with `a e^{σ' - σ} ≤ |κ| ≤ m e^{σ' - σ}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype

/-- A closed set which does not meet the finite set `Z` does not meet the discs of large depth at the points of `Z`. -/
theorem exists_discPart_disjoint {X : NodedSurface} {Z K : Set X.S} (hZ : Z.Finite) {d : X.S → OpenPartialHomeomorph X.S ℂ} (hd : ∀ z ∈ Z, X.IsHolChart (d z) z) (hK : IsClosed K) (h : ∀ z ∈ Z, z ∉ K) : ∃ ℓ : ℝ, ∀ y ∈ K, y ∉ discPart d Z ℓ := by
  choose! L hL using fun z hz => exists_disc_subset (hd z hz) (hK.isOpen_compl.mem_nhds (h z hz))
  obtain ⟨M, hM⟩ := (hZ.image L).bddAbove
  refine ⟨M, fun y hy => ?_⟩
  rintro ⟨z, hz, h1, h2⟩
  exact hL z hz y h1 (h2.trans_le (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, hM (mem_image_of_mem L hz)]))) hy

variable {X : ChartData δ}

/-- **A field of discs has the same coordinates at members which agree up to a large depth**, near the centre: the local form depends on the parameters and on the map on a compact part of the core only. -/
theorem exists_reads_same {z : (NodedSurface.sigma X.Y).S} {hz : z ∈ X.B.neg ∪ X.B.pos} {d : DiscFam δ} (h : HasDiscForm X X.center hz d) :
    ∃ ℓ : ℝ, ∃ U ∈ 𝓝 X.center, ∀ q ∈ U, ∀ q' ∈ U, ∀ (hq : q ∈ X.O) (hq' : q' ∈ X.O), AgreesToDepth X.𝓕.𝔅.chart ℓ ⟨q, hq⟩ ⟨q', hq'⟩ →
      ∃ k, Reads X q hz (d (X.glued q hq)) k ∧ Reads X q' hz (d (X.glued q' hq')) k := by
  obtain ⟨m, K, 𝒰, l, G, a1, -, a3, a4, -, a6⟩ := h
  have b1 : (⋃ i, (X.A.Υ i : Set X.Srf.S)).Finite := finite_iUnion fun i => (X.A.Υ i).finite_toSet
  have b2 : X.B.neg ∪ X.B.pos ⊆ X.B.punct := fun z hz => hz.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
  obtain ⟨ℓ, hℓ⟩ := exists_discPart_disjoint (X := X.Srf) (X.hB.finite_punct.subset b2) (fun z _ => isHolChart_discs X z) (a1.1.isClosed.union b1.isClosed) fun z hz h => by
    rcases h with h | h
    · exact a1.2 z h (Or.inl (b2 hz))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact X.A.off i z hi (b2 hz)
  refine ⟨ℓ, _, a6.and ((X.toFam.eventually_mem a1 a3.dom a4).and (CenterFam.visible_center (A := X.toFam) a1)), fun q ⟨c1, c2, c3⟩ q' ⟨c1', c2', c3'⟩ hq hq' ha => ⟨_, c1 hq, ?_⟩⟩
  have e1 : X.𝓕.famPar q' = X.𝓕.famPar q := AgreesOff.famPar_eq ha
  have e2 : EqOn (uOf q') (uOf q) K := fun y hy => AgreesOff.mapOf_eq ha (fun i υ hυ => hℓ υ (Or.inr (mem_iUnion.2 ⟨i, hυ⟩))) (fun h => a1.2 y hy (Or.inl h)) (hℓ y (Or.inl hy)) (c3 y hy).1 (c3 y hy).2 (c3' y hy).2
  have e3 : l (X.𝓕.famPar q') (uOf q') = l (X.𝓕.famPar q) (uOf q) := (a3.eq_of_eqOn c2' e2).trans (congrArg (fun a => l a (uOf q)) e1)
  have := c1' hq'
  rwa [e3] at this

/-- The disc `h_z` of the chart is not zero near `z`, off `z`. -/
theorem free_ne_zero' {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) : ∀ᶠ y in 𝓝[≠] z, y ∈ (X.𝓕.𝔅.free z hz).source ∧ ‖X.𝓕.𝔅.free z hz y‖ < 1 ∧ X.𝓕.𝔅.free z hz y ≠ 0 := by
  have hh := X.𝓕.𝔅.free_hol z hz
  have h1 : ∀ᶠ y in 𝓝 z, y ∈ (X.𝓕.𝔅.free z hz).source := (X.𝓕.𝔅.free z hz).open_source.mem_nhds hh.1
  have h2 : ∀ᶠ y in 𝓝 z, ‖X.𝓕.𝔅.free z hz y‖ < 1 := by
    filter_upwards [(tendsto_chart hh).eventually (ball_mem_nhds (0 : ℂ) one_pos)] with y hy using mem_ball_zero_iff.1 hy
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with y a b c
  refine ⟨a, b, fun h => c ?_⟩
  exact (X.𝓕.𝔅.free z hz).injOn a hh.1 (h.trans hh.2.1.symm)

/-- **The ratio of the normalized coordinates.** Let `X'`, `X` be charts at the same building, `C` the transition, and `d` a field of discs. For `q'` near the centre of `X'` and `q''` near the centre of `X` which agrees with `C(q')` up to the depth `ℓ`: at a free puncture `z` of `X` the coordinate of the class `d` on `Ψ'(q')`, normalized with the scale `σ'`,
is `κ` times the one on `Ψ(q'')`, normalized with the scale `σ`, if the points `[y]` of the two members are identified, and `a e^{σ' - σ} ≤ |κ| ≤ m e^{σ' - σ}`; `ℓ`, `a`, `m` do not depend on `σ`, `σ'`, `q'`, `q''`, and `ℓ` does not depend on `X'`. -/
theorem exists_coord_ratio {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : IsDiscField V d) (hV : X.glued X.center X.center_mem ∈ V) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) :
    ∃ (ℓ : ℝ), ∃ U ∈ 𝓝 X.center, ∀ {X' : ChartData δ} {Φ₀ : Building.Iso (X'.toFam.glued X'.toFam.center X'.toFam.center_mem) (X.glued X.center X.center_mem)} (C : FamChange X'.toFam X X.center_mem Φ₀), ∃ a m : ℝ, 0 < a ∧ ∀ᶠ q' in 𝓝 X'.center, ∀ (hq'O : q' ∈ X'.O) (hq' : q' ∈ X'.toFam.O) (hq : C.f q' ∈ X.O) (F : Building.Iso (X'.toFam.glued q' hq') (X.glued (C.f q') hq)), C.Over hq' hq F →
      ∀ q'' ∈ U, ∀ hq'' : q'' ∈ X.O, AgreesToDepth X.𝓕.𝔅.chart ℓ ⟨C.f q', hq⟩ ⟨q'', hq''⟩ → ∀ (σ σ' : ℝ) (x : (X'.glued q' hq'O).dom.S), F.φ.φ x = X.pr (C.f q') z →
        ∀ h' ∈ normDiscs X' d σ' q' hq'O x, ∀ h ∈ normDiscs X d σ q'' hq'' (X.pr q'' z), ∃ κ : ℂ, a * Real.exp (σ' - σ) ≤ ‖κ‖ ∧ ‖κ‖ ≤ m * Real.exp (σ' - σ) ∧ ∀ᶠ y in 𝓝 z, h'.1 (F.φ.symm.φ (X.pr (C.f q') y)) = κ * h.1 (X.pr q'' y) := by
  obtain ⟨ℓ, U, hU, h1⟩ := exists_reads_same (hd.form X hV z hz)
  refine ⟨ℓ, U, hU, fun {X' Φ₀} C => ?_⟩
  obtain ⟨z₁, hz₁, a, m, ha, -, h2⟩ := C.exists_ratio hz
  refine ⟨a, m, ha, ?_⟩
  filter_upwards [h2, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hU), eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually (hd.near X hV))] with q' e1 e2 e3 hq'O hq' hq F hF q'' hq''U hq'' hag σ σ' x hx h' hh' h hh
  obtain ⟨f1, A, f2, f3, f4⟩ := e1 hq' hq F hq'O hF
  obtain ⟨k, ⟨g1, g2, g3⟩, ⟨g4, g5, g6⟩⟩ := h1 _ (e2 hq') _ hq''U hq hq'' hag
  obtain rfl : x = F.φ.symm.φ (X.pr (C.f q') z) := by rw [← hx]; exact (F.φ.symm_φ_apply _).symm
  have hx' : X'.pr q' z₁ = F.φ.symm.φ (X.pr (C.f q') z) := by rw [← f1]; exact (F.φ.symm_φ_apply _).symm
  obtain ⟨n1, n2⟩ := hh'
  obtain ⟨n3, n4⟩ := hh
  -- the classes
  have r1 : d (X.glued (C.f q') hq) (X.pr (C.f q') z) = DiscAt.mk (CoordAt.pull F.φ.symm h') :=
    (hd.natural _ _ F.symm (e3 hq' hq) _ (by rw [free_glued]; exact mem_image_of_mem _ hz)).symm.trans (congrArg (DiscAt.pull F.φ.symm) n1)
  obtain ⟨c, hc, r2⟩ := DiscAt.mk_eq.1 (r1.symm.trans g2)
  obtain ⟨c₂, hc₂, r3⟩ := DiscAt.mk_eq.1 (n3.symm.trans g5)
  have t0 : ∀ q : X.Sp 0, Tendsto (X.pr q) (𝓝 z) (𝓝 (X.pr q z)) := fun q => MultiDisks.continuousAt_proj _ (MultiDisks.core_subset_dom (free_mem_core hz q))
  have r4 : ∀ᶠ y in 𝓝 z, h'.1 (F.φ.symm.φ (X.pr (C.f q') y)) = c / c₂ * h.1 (X.pr q'' y) := by
    filter_upwards [(t0 _).eventually r2, (t0 _).eventually r3, g3, g6] with y a1 a2 a3 a4
    have a1 : h'.1 (F.φ.symm.φ (X.pr (C.f q') y)) = c * g1.1 (X.pr (C.f q') y) := a1
    rw [a1, a2, a3, a4]; field_simp
  -- the limits
  have hn := free_ne_zero' hz
  have s1 : Tendsto (X.pr (C.f q')) (𝓝[≠] z) (𝓝[≠] X.pr (C.f q') z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(t0 _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hn] with y ⟨a1, a2, a3⟩ h
    refine a3 ?_
    have b1 := (bigDisc_pr (p := C.f q') hz a1 a2).1
    rw [← b1, show X.pr (C.f q') y = X.pr (C.f q') z from h]
    exact (bigDisc_hol (p := C.f q') hz).2.1
  have s2 : Tendsto (fun y => F.φ.symm.φ (X.pr (C.f q') y)) (𝓝[≠] z) (𝓝 (X'.pr q' z₁)) := by
    rw [hx']; exact (F.φ.symm.φ.continuous.tendsto _).comp ((t0 _).mono_left nhdsWithin_le_nhds)
  set w : (NodedSurface.sigma X.Y).S → ℂ := fun y => bigDisc q' hz₁ (F.φ.symm.φ (X.pr (C.f q') y)) with hw
  have hχ := bigDisc_hol (p := q') hz₁
  have s3 : Tendsto w (𝓝[≠] z) (𝓝 0) := (tendsto_chart hχ).comp s2
  have s4 : ∀ᶠ y in 𝓝[≠] z, X'.pr q' ((X'.𝓕.𝔅.free z₁ hz₁).symm (w y)) = F.φ.symm.φ (X.pr (C.f q') y) := by
    filter_upwards [s2.eventually (eventually_left_inv hχ)] with y hy
    rw [← bigDisc_symm hz₁]; exact hy
  have s5 : ∀ᶠ y in 𝓝[≠] z, w y ≠ 0 := by
    filter_upwards [s1.eventually self_mem_nhdsWithin, s2.eventually ((bigDisc q' hz₁).open_source.mem_nhds hχ.1)] with y a1 a2 a3
    have b1 := (bigDisc q' hz₁).injOn a2 hχ.1 (a3.trans hχ.2.1.symm)
    rw [hx'] at b1
    exact a1 (F.φ.symm.φ.injective b1)
  have hh₁ := X'.𝓕.𝔅.free_hol z₁ hz₁
  have s6 : ∀ᶠ y in 𝓝[≠] z, X'.𝓕.𝔅.free z₁ hz₁ ((X'.𝓕.𝔅.free z₁ hz₁).symm (w y)) = w y := s3.eventually (eventually_right_inv hz₁)
  have s7 : Tendsto (fun y => (X'.𝓕.𝔅.free z₁ hz₁).symm (w y)) (𝓝[≠] z) (𝓝[≠] z₁) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_chart_symm hh₁).comp s3, ?_⟩
    filter_upwards [s5, s6] with y a1 a2 h
    refine a1 (a2.symm.trans ?_)
    rw [show (X'.𝓕.𝔅.free z₁ hz₁).symm (w y) = z₁ from h]; exact hh₁.2.1
  have t1 := (n2 z₁ hz₁ hx').comp s7
  have t2 := n4 z hz rfl
  have t3 := (f4.comp s1).mul t1
  have t4 : Tendsto (fun y => ‖c / c₂‖ * (‖h.1 (X.pr q'' y)‖ / ‖X.𝓕.𝔅.free z hz y‖)) (𝓝[≠] z) (𝓝 (A * Real.exp σ')) := by
    refine t3.congr' ?_
    filter_upwards [s4, s5, s6, hn, nhdsWithin_le_nhds r4] with y a1 a2 a3 ⟨a4, a5, a6⟩ a7
    change ‖w y‖ / ‖bigDisc (C.f q') hz (X.pr (C.f q') y)‖ * (‖h'.1 (X'.pr q' ((X'.𝓕.𝔅.free z₁ hz₁).symm (w y)))‖ / ‖X'.𝓕.𝔅.free z₁ hz₁ ((X'.𝓕.𝔅.free z₁ hz₁).symm (w y))‖) = _
    rw [a3, a1, a7, (bigDisc_pr hz a4 a5).1, norm_mul]
    have b1 := norm_ne_zero_iff.2 a2
    field_simp
  have := neBot_nhdsNE_surface z
  have t5 : ‖c / c₂‖ * Real.exp σ = A * Real.exp σ' := tendsto_nhds_unique (t2.const_mul _) t4
  have t6 : ‖c / c₂‖ = A * Real.exp (σ' - σ) := by rw [Real.exp_sub, ← mul_div_assoc, ← t5, mul_div_cancel_right₀ _ (Real.exp_pos σ).ne']
  refine ⟨c / c₂, ?_, ?_, r4⟩ <;> rw [t6]
  · exact mul_le_mul_of_nonneg_right f2 (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right f3 (Real.exp_pos _).le

end SFT.Perturbation
