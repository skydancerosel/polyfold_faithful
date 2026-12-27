import SFT.Perturbation.UniqueSurfaces
import SFT.Perturbation.DecompositionRatioChange
import SFT.Perturbation.DecompositionCompose
import SFT.Perturbation.SameShapeNecks

/-!
# The necks of a decomposition

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

Let `D` be an exact decomposition of a building `α ≅ Ψ(x)` into buildings `β_b ≅ Ψ_b(q_b)`, with the normalized coordinates of the scale `σ`. The ends of the pieces are indexed by the free punctures of the charts `X_b`, and the discs `|h_z| < 1` of these charts are coordinates around the ends which do not depend on `D`.

* `IsRatio`: the ratio of the normalized coordinates to those of the chart lies between `½ e^σ` and `2 e^σ`; **`eventually_isRatio`**: this holds near the centre, for large `σ`.
* **`Decomposition.neckData`**: `D` satisfies `NeckData`, for large depths `L`.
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

/-! ## 1. Charts and isomorphisms -/

/-- **A holomorphic coordinate pushed forward by an isomorphism.** -/
theorem NodedSurface.IsHolChart.push_iso {X Y : NodedSurface} (f : X.Iso Y) {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) :
    ∃ φ' : OpenPartialHomeomorph Y.S ℂ, Y.IsHolChart φ' (f.φ x) ∧ (∀ y, φ' (f.φ y) = φ y) ∧ φ'.target = φ.target ∧ ∀ w, φ'.symm w = f.φ (φ.symm w) := by
  refine ⟨f.φ.toHomeomorph.symm.toOpenPartialHomeomorph.trans φ, ⟨?_, ?_, fun y hy => ?_⟩, fun y => ?_, ?_, fun w => rfl⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨mem_univ _, ?_⟩
    change f.φ.symm (f.φ x) ∈ φ.source
    rw [f.φ.symm_apply_apply]; exact hφ.1
  · change φ (f.φ.symm (f.φ x)) = 0
    rw [f.φ.symm_apply_apply]; exact hφ.2.1
  · have h1 : f.φ.symm y ∈ φ.source := by rw [OpenPartialHomeomorph.trans_source] at hy; exact hy.2
    obtain ⟨h2, h3⟩ := hφ.2.2 _ h1
    have h4 : HolFun X.j φ (f.φ.symm y) := ⟨_, h2.hasMFDerivAt, h3⟩
    obtain ⟨T, t1, t2⟩ := HolFun.comp_intertwines (Θ := f.φ.symm) h4 (isLocalHolIso_iso f.symm y).hol.self_of_nhds
    have t3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (f.φ.toHomeomorph.symm.toOpenPartialHomeomorph.trans φ) y T := t1
    refine ⟨t3.mdifferentiableAt, fun v => ?_⟩
    rw [t3.mfderiv]; exact t2 v
  · change φ (f.φ.symm (f.φ y)) = φ y
    rw [f.φ.symm_apply_apply]
  · rw [OpenPartialHomeomorph.trans_target]
    ext w; simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Perturbation

/-! ## 2. The ratio of the coordinates -/

/-- **The normalized coordinates of the scale `σ` at `[z]`**, with `{|w| < 1}` in their range, have a ratio to `h_z` between `½ e^σ` and `2 e^σ`. -/
def IsRatio (X : ChartData δ) (d : DiscFam δ) (σ : ℝ) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) (q : X.Sp 0) : Prop :=
  ∀ hq : q ∈ X.O, ∀ (φ : OpenPartialHomeomorph (X.glued q hq).dom.S ℂ) (hφ : (X.glued q hq).dom.IsHolChart φ (X.pr q z)), CoordAt.ofChart hφ ∈ normDiscs X d σ q hq (X.pr q z) → ball 0 1 ⊆ φ.target →
    ∀ w ∈ ball (0 : ℂ) 1, ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ φ.symm w = X.pr q ((X.𝓕.𝔅.free z hz).symm ζ) ∧ Real.exp σ * ‖ζ‖ ≤ 2 * ‖w‖ ∧ ‖w‖ ≤ 2 * Real.exp σ * ‖ζ‖

/-- **For large `σ` this holds near the centre.** -/
theorem eventually_isRatio (X : ChartData δ) {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : IsDiscField V d) (hV : X.glued X.center X.center_mem ∈ V) :
    ∀ᶠ σ : ℝ in atTop, ∀ᶠ q in 𝓝 X.center, ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), IsRatio X d σ hz q := by
  have hf : Finite ↥(X.B.neg ∪ X.B.pos) := (X.hB.finite_neg.union X.hB.finite_pos).to_subtype
  have h1 : ∀ z : ↥(X.B.neg ∪ X.B.pos), ∀ᶠ σ : ℝ in atTop, ∀ᶠ q in 𝓝 X.center, IsRatio X d σ z.2 q := fun z => by
    obtain ⟨ρ₀, h0, h1⟩ := exists_normRadius (hd.form X hV z.1 z.2)
    have h2 : ∀ᶠ σ : ℝ in atTop, 2 / (ρ₀ / 2) ≤ Real.exp σ := Real.tendsto_exp_atTop.eventually_ge_atTop _
    filter_upwards [h2] with σ h2
    filter_upwards [h1] with q h3 hq φ hφ hN ht w hw
    obtain ⟨ζ, -, a1, a2, a3, a4⟩ := h3 hq (ρ₀ / 2) (by linarith) σ (by rwa [div_le_iff₀ (by positivity)] at h2) φ hφ hN ht w hw
    exact ⟨ζ, a1, a2, a3, a4⟩
  filter_upwards [eventually_all.2 h1] with σ h2
  filter_upwards [eventually_all.2 h2] with q h3 z hz using h3 ⟨z, hz⟩

end Perturbation

/-! ## 3. The ends of a decomposition -/

section Ends

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {X : ChartData δ} {Xb : p.floorPieces → ChartData δ}
  {ρ : EndStraightening H} {L σ : ℝ} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b)))

theorem chartEnds_mem {Xb : p.floorPieces → ChartData δ} (e : chartEnds Xb) : e.1.2 ∈ (Xb e.1.1).B.neg ∪ (Xb e.1.1).B.pos := e.2

/-- The coordinate `h_z⁻¹` of the chart `X_b` around the end `e = (b, z)`, on `β_b`. -/
def endPt (e : chartEnds Xb) (ζ : ℂ) : Σ b, (β b).dom.S := pieceAt Ψ e.1.1 (((Xb e.1.1).𝓕.𝔅.free e.1.2 (chartEnds_mem e)).symm ζ)

/-- The end of `β_b` which belongs to the free puncture `z` of `X_b`. -/
def endAt (e : chartEnds Xb) : Σ b, (β b).dom.S := pieceAt Ψ e.1.1 e.1.2

theorem endPt_zero (e : chartEnds Xb) : endPt Ψ e 0 = endAt Ψ e := by rw [endPt, free_symm_zero]; rfl

theorem apply_pieceAt (b : p.floorPieces) (z : (NodedSurface.sigma (Xb b).Y).S) : (Ψ b).φ.φ (pieceAt Ψ b z).2 = (Xb b).pr (q b) z := (Ψ b).φ.φ_symm_apply _

theorem endAt_mem (e : chartEnds Xb) : endAt Ψ e ∈ freeEnds β := by
  refine ((Ψ e.1.1).mem_free _).1 ?_
  have h1 : (Ψ e.1.1).φ.φ (endAt Ψ e).2 = (Xb e.1.1).pr (q e.1.1) e.1.2 := apply_pieceAt Ψ _ _
  rw [h1, free_glued]
  exact mem_image_of_mem _ (chartEnds_mem e)

theorem endAt_injective : Injective (endAt Ψ) := by
  rintro ⟨⟨b, z⟩, h⟩ ⟨⟨b', z'⟩, h'⟩ h1
  obtain rfl : b = b' := congrArg Sigma.fst h1
  have h2 : (pieceAt Ψ b z).2 = (pieceAt Ψ b z').2 := eq_of_heq (Sigma.mk.inj h1).2
  have h3 : (Xb b).pr (q b) z = (Xb b).pr (q b) z' := by rw [← apply_pieceAt Ψ, ← apply_pieceAt Ψ, h2]
  obtain rfl := MultiDisks.injOn_core _ (free_mem_core (X := Xb b) h (q b)) (free_mem_core (X := Xb b) h' (q b)) h3
  rfl

theorem exists_endAt {x : Σ b, (β b).dom.S} (hx : x ∈ freeEnds β) : ∃ e : chartEnds Xb, endAt Ψ e = x := by
  obtain ⟨b, y⟩ := x
  have h1 := ((Ψ b).mem_free y).2 hx
  rw [free_glued] at h1
  obtain ⟨z, hz, h2⟩ := h1
  refine ⟨⟨⟨b, z⟩, hz⟩, ?_⟩
  have h3 : (Ψ b).φ.symm.φ ((Xb b).pr (q b) z) = y := by rw [h2]; exact (Ψ b).φ.symm_φ_apply y
  exact congrArg (Sigma.mk b) h3

theorem continuousOn_endPt (e : chartEnds Xb) : ContinuousOn (endPt Ψ e) (ball 0 1) := by
  refine continuous_sigmaMk.comp_continuousOn ((Ψ e.1.1).φ.symm.φ.continuous.comp_continuousOn ?_)
  have h1 := (bigDisc (q e.1.1) (chartEnds_mem e)).continuousOn_symm
  rw [bigDisc_target] at h1
  exact h1.congr fun w _ => (bigDisc_symm (chartEnds_mem e) w).symm

theorem injOn_endPt (e : chartEnds Xb) : InjOn (endPt Ψ e) (ball 0 1) := by
  intro w hw w' hw' h
  have h2 := (Ψ e.1.1).φ.symm.φ.injective (eq_of_heq (Sigma.mk.inj h).2)
  rw [← bigDisc_symm (chartEnds_mem e), ← bigDisc_symm (chartEnds_mem e)] at h2
  exact (bigDisc (q e.1.1) (chartEnds_mem e)).symm.injOn (by rw [OpenPartialHomeomorph.symm_source, bigDisc_target]; exact hw) (by rw [OpenPartialHomeomorph.symm_source, bigDisc_target]; exact hw') h2

theorem isOpen_endPt (e : chartEnds Xb) {U : Set ℂ} (hU : U ⊆ ball 0 1) (ho : IsOpen U) : IsOpen (endPt Ψ e '' U) := by
  have h1 := (bigDisc (q e.1.1) (chartEnds_mem e)).isOpen_image_symm_of_subset_target ho (by rwa [bigDisc_target])
  have h2 := isOpenMap_sigmaMk (σ := fun b => (β b).dom.S) (i := e.1.1) _ ((Ψ e.1.1).φ.symm.φ.toHomeomorph.isOpenMap _ h1)
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, congrArg (fun y => (⟨e.1.1, (Ψ e.1.1).φ.symm.φ y⟩ : Σ b, (β b).dom.S)) (bigDisc_symm (chartEnds_mem e) w)⟩
  · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    exact ⟨w, hw, (congrArg (fun y => (⟨e.1.1, (Ψ e.1.1).φ.symm.φ y⟩ : Σ b, (β b).dom.S)) (bigDisc_symm (chartEnds_mem e) w)).symm⟩

variable {Ψ}

/-- **The coordinates of an exact decomposition** and those of the charts. -/
theorem Decomposition.exists_ratio_end {D : Decomposition ρ L db β α} (hD : D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b)))) (hr : ∀ b z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz (q b))
    (e : chartEnds Xb) {w : ℂ} (hw : ‖w‖ < 1) : ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ (⟨e.1.1, (D.φ (endAt Ψ e)).symm w⟩ : Σ b, (β b).dom.S) = endPt Ψ e ζ ∧ Real.exp σ * ‖ζ‖ ≤ 2 * ‖w‖ ∧ ‖w‖ ≤ 2 * Real.exp σ * ‖ζ‖ := by
  obtain ⟨⟨b, z⟩, hz⟩ := e
  have hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos := hz
  set e : chartEnds Xb := ⟨⟨b, z⟩, hz⟩ with he
  obtain ⟨h1, h', h2, h3⟩ := hD.coord _ (endAt_mem Ψ e)
  have h1 : (β b).dom.IsHolChart (D.φ (endAt Ψ e)) (pieceAt Ψ b z).2 := h1
  obtain ⟨φ', a1, a2, a3, a4⟩ := h1.push_iso (Ψ b).φ
  have hx : (Ψ b).φ.φ (pieceAt Ψ b z).2 = (Xb b).pr (q b) z := apply_pieceAt Ψ b z
  have a1' : ((Xb b).glued (q b) (hq b)).dom.IsHolChart φ' ((Xb b).pr (q b) z) := hx ▸ a1
  have h2 : h' ∈ normDiscs (Xb b) (db b) σ (q b) (hq b) ((Ψ b).φ.φ (pieceAt Ψ b z).2) := h2
  have h3 : ∀ᶠ y in 𝓝 (pieceAt Ψ b z).2, D.φ (endAt Ψ e) y = h'.1 ((Ψ b).φ.φ y) := h3
  have h4 : ∀ᶠ y in 𝓝 ((Xb b).pr (q b) z), φ' y = h'.1 y := by
    have t : Tendsto (Ψ b).φ.symm.φ (𝓝 ((Xb b).pr (q b) z)) (𝓝 (pieceAt Ψ b z).2) := (Ψ b).φ.symm.φ.continuous.continuousAt
    filter_upwards [t.eventually h3] with y hy
    have e1 : (Ψ b).φ.φ ((Ψ b).φ.symm.φ y) = y := (Ψ b).φ.φ_symm_apply y
    rw [e1] at hy
    exact (congrArg φ' e1).symm.trans ((a2 _).trans hy)
  have hN : CoordAt.ofChart a1' ∈ normDiscs (Xb b) (db b) σ (q b) (hq b) ((Xb b).pr (q b) z) := by
    have key : ∀ x' : ((Xb b).glued (q b) (hq b)).dom.S, x' = (Xb b).pr (q b) z → ∀ h' : CoordAt ((Xb b).glued (q b) (hq b)).dom x', h' ∈ normDiscs (Xb b) (db b) σ (q b) (hq b) x' → (∀ᶠ y in 𝓝 ((Xb b).pr (q b) z), φ' y = h'.1 y) →
        CoordAt.ofChart a1' ∈ normDiscs (Xb b) (db b) σ (q b) (hq b) ((Xb b).pr (q b) z) := by
      rintro _ rfl h' ⟨b1, b2⟩ h4
      refine ⟨b1.trans (DiscAt.mk_eq.2 ⟨1, one_ne_zero, h4.mono fun y hy => ?_⟩), fun z' hz' h5 => (b2 z' hz' h5).congr' ?_⟩
      · change h'.1 y = 1 * φ' y
        rw [one_mul, hy]
      · have t : Tendsto ((Xb b).pr (q b)) (𝓝 z') (𝓝 ((Xb b).pr (q b) z)) := by
          rw [← h5]; exact MultiDisks.continuousAt_proj _ (MultiDisks.core_subset_dom (free_mem_core hz' _))
        filter_upwards [nhdsWithin_le_nhds (t.eventually h4)] with y hy
        change ‖h'.1 _‖ / _ = ‖φ' _‖ / _
        rw [hy]
    exact key _ hx h' h2 h4
  have ht : ball (0 : ℂ) 1 ⊆ φ'.target := fun w hw => by
    rw [a3]; exact mem_target_of_isDiscs D.discs (endAt_mem Ψ e) (mem_ball_zero_iff.1 hw)
  obtain ⟨ζ, c1, c2, c3, c4⟩ := hr b z hz (hq b) φ' a1' hN ht w (mem_ball_zero_iff.2 hw)
  refine ⟨ζ, c1, ?_, c3, c4⟩
  have c5 : (D.φ (endAt Ψ e)).symm w = (Ψ b).φ.symm.φ ((Xb b).pr (q b) (((Xb b).𝓕.𝔅.free z hz).symm ζ)) := by
    rw [← c2, a4]; exact ((Ψ b).φ.symm_φ_apply _).symm
  exact congrArg (Sigma.mk b) c5

/-- **The coordinates of the decomposition at the ends** are up to a factor between `½ e^σ` and `2 e^σ` those of the charts `X_b`. -/
def Decomposition.HasRatio (D : Decomposition ρ L db β α) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (σ : ℝ) : Prop :=
  ∀ (e : chartEnds Xb) (w : ℂ), ‖w‖ < 1 → ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ (⟨e.1.1, (D.φ (endAt Ψ e)).symm w⟩ : Σ b, (β b).dom.S) = endPt Ψ e ζ ∧ Real.exp σ * ‖ζ‖ ≤ 2 * ‖w‖ ∧ ‖w‖ ≤ 2 * Real.exp σ * ‖ζ‖

/-! ## 4. The gluing map -/

/-- `Θ` is a local isomorphism on its domain. -/
theorem Decomposition.isLocalHolIso_dom [Finite p.floorPieces] (D : Decomposition ρ L db β α) {b : p.floorPieces} {y : (β b).dom.S} (hy : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.dom (endDiscs D.φ) D.r univ) : IsLocalHolIso (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y := by
  have ho : IsOpen (D.𝔓.dom (endDiscs D.φ) D.r univ) := isOpen_dom_endDiscs D.gluing.discs ((finite_freeEnds β).subset D.ends) D.r_pos D.r_lt.le D.gluing.pairs.c_lt
  have hT := isTop_endDiscs D.discs
  have h1 : ∀ᶠ y' in 𝓝 (⟨b, y⟩ : Σ b, (β b).dom.S), y' ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := ho.mem_nhds hy
  -- a neighbourhood in which no two points are identified
  have h2 : ∃ W ∈ 𝓝 (⟨b, y⟩ : Σ b, (β b).dom.S), ∀ e ∈ D.𝔓.A, ∀ u ∈ W, ∀ v ∈ W, ¬ D.𝔓.Rel (endDiscs D.φ) D.r e u v := by
    by_cases h : ∃ e ∈ D.𝔓.A, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e
    · obtain ⟨e, he, h3⟩ := h
      refine ⟨_, (hT.isOpen e (D.ends he)).mem_nhds h3, fun e' he' u hu v hv h4 => ?_⟩
      obtain ⟨-, ⟨h5, -⟩, ⟨h6, -⟩, -⟩ := h4
      obtain rfl := D.gluing.discs.disj _ he _ he' u hu h5
      exact D.gluing.pairs.ne _ he (D.gluing.discs.disj _ he _ (D.gluing.pairs.mem _ he) v hv h6).symm
    · push Not at h
      refine ⟨⋂ e ∈ D.𝔓.A, {u | u ∈ (endDiscs D.φ).D e ∧ ‖(endDiscs D.φ).h e u‖ ≤ D.r}ᶜ, (biInter_mem ((finite_freeEnds β).subset D.ends)).2 fun e he => (hT.isClosed e (D.ends he) _ D.r_lt).isOpen_compl.mem_nhds fun h3 => h e he h3.1, fun e he u hu v hv h4 => ?_⟩
      exact mem_iInter₂.1 hu e he ⟨h4.2.1.1, h4.2.1.2.le⟩
  obtain ⟨W, hW, h3⟩ := h2
  have hc : ContinuousAt (fun y => (⟨b, y⟩ : Σ b, (β b).dom.S)) y := (continuous_sigmaMk (σ := fun b => (β b).dom.S)).continuousAt
  refine ⟨?_, _, hc (inter_mem h1 hW), fun u hu v hv h => ?_⟩
  · filter_upwards [hc.eventually h1] with y' h4 using D.hol b y' h4
  · rcases (D.gluing.eq_iff _ hu.1 _ hv.1).1 h with h4 | ⟨e, he, h4⟩
    · exact eq_of_heq (Sigma.mk.inj h4).2
    · exact (h3 e he _ hu.2 _ hv.2 h4).elim

theorem Decomposition.map_nhds_dom [Finite p.floorPieces] (D : Decomposition ρ L db β α) {y : Σ b, (β b).dom.S} (hy : y ∈ D.𝔓.dom (endDiscs D.φ) D.r univ) : Filter.map D.Θ (𝓝 y) = 𝓝 (D.Θ y) := by
  obtain ⟨b, y⟩ := y
  obtain ⟨e, h1, h2, -⟩ := (D.isLocalHolIso_dom hy).exists_local_homeo
  have h3 := e.map_nhds_eq h1
  rw [show (e : (β b).dom.S → α.dom.S) = fun y => D.Θ ⟨b, y⟩ from funext h2] at h3
  have h4 := (IsOpenEmbedding.sigmaMk (σ := fun b => (β b).dom.S) (i := b)).map_nhds_eq y
  rw [← h4, Filter.map_map]
  exact h3

theorem dom_mono {S E : Type} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {r r' : ℝ} (h : r' ≤ r) : 𝔓.dom 𝔇 r' univ ⊆ 𝔓.dom 𝔇 r univ :=
  fun _ hp => ⟨hp.1, fun e he hc hpe => (hp.2 e he hc hpe).trans_le (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

/-- The gluing followed by an injective map. -/
theorem IsEndGluing.comp_injective {S T T' E : Type} {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T} (h : IsEndGluing r U 𝔇 𝔓 Θ R) {f : T → T'} (hf : Injective f) : IsEndGluing r U 𝔇 𝔓 (fun p => f (Θ p)) (f '' R) where
  discs := h.discs
  pairs := h.pairs
  onto t := by
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (h.onto t).1 ht
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact mem_image_of_mem _ ((h.onto _).2 ⟨p, hp, rfl⟩)
  eq_iff p hp q hq := hf.eq_iff.trans (h.eq_iff p hp q hq)

/-- The radius of the inner circle, for the scale `σ`. -/
def baseRad (σ : ℝ) : ℝ := 1 / (4 * Real.exp σ * 5 ^ 5)

theorem baseRad_pos (σ : ℝ) : 0 < baseRad σ := by unfold baseRad; positivity

/-- **The necks of an exact decomposition.** -/
theorem Decomposition.HasRatio.neckData {D : Decomposition ρ L db β α} {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} (hr : D.HasRatio Ψ σ) (hσ : 0 ≤ σ) (hL : Real.exp (-2 * Real.pi * (L + 4)) < 1 / 25000) (hD : D.IsExact N)
    {β' : Building H 3 (δ.δ 0).δ} (Ψ₀ : Building.Iso α β') :
    NeckData (endDiscs D.φ) D.𝔓 (D.r * Real.exp (-2 * Real.pi * (L + 4))) (fun y => Ψ₀.φ.φ (D.Θ y)) (Ψ₀.φ.φ '' D.R) (endAt Ψ) (endPt Ψ) (fun e w => ⟨e.1.1, (D.φ (endAt Ψ e)).symm w⟩) (Real.exp σ) (baseRad σ) := by
  have : Finite p.floorPieces := inferInstance
  set r := D.r * Real.exp (-2 * Real.pi * (L + 4)) with hrd
  have h0 : 0 < r := mul_pos D.r_pos (Real.exp_pos _)
  have h1 : r ≤ D.r := mul_le_of_le_one_right D.r_pos.le (hL.le.trans (by norm_num))
  have hdom : D.𝔓.dom (endDiscs D.φ) r univ ⊆ D.𝔓.dom (endDiscs D.φ) D.r univ := dom_mono h1
  have hG := D.gluing.shrink D.r_lt.le h0 h1 fun e he => hD.long e he
  have hT := isTop_endDiscs D.discs
  have hf := endAt_mem Ψ
  have hκ : Real.exp σ * baseRad σ = 1 / 12500 := by
    unfold baseRad
    have := (Real.exp_pos σ).ne'
    field_simp; norm_num
  have hΘ : ∀ y ∈ D.𝔓.dom (endDiscs D.φ) r univ, Filter.map (fun y => Ψ₀.φ.φ (D.Θ y)) (𝓝 y) = 𝓝 (Ψ₀.φ.φ (D.Θ y)) := fun y hy => by
    change Filter.map (Ψ₀.φ.φ ∘ D.Θ) (𝓝 y) = _
    rw [← Filter.map_map, D.map_nhds_dom (hdom hy)]
    exact Ψ₀.φ.φ.toHomeomorph.map_nhds_eq _
  exact
  { glue := hG.comp_injective Ψ₀.φ.φ.injective
    r_pos := h0
    κ_pos := Real.one_le_exp hσ
    t_pos := baseRad_pos σ
    small := by
      have : 4 * Real.exp σ * (baseRad σ * 5 ^ 5) = 4 * (Real.exp σ * baseRad σ) * 5 ^ 5 := by ring
      rw [this, hκ]; norm_num
    r_lt := by
      rw [hκ]
      have : r < 1 / 25000 := (mul_le_of_le_one_left (Real.exp_pos _).le D.r_lt.le).trans_lt hL
      linarith
    ε_inj := endAt_injective Ψ
    ε_onto := fun x hx => exists_endAt Ψ (D.ends hx)
    disj := fun e e' y h h' => endAt_injective Ψ (D.discs.disj _ (hf e) _ (hf e') y h h')
    isOpen_D := fun e => hT.isOpen _ (hf e)
    cont_h := fun e => hT.cont _ (hf e)
    k_mem := fun e w hw => symm_mem_endDiscs D.discs (hf e) hw
    k_onto := fun e y hy => by
      obtain ⟨y', rfl, h2, h3⟩ := exists_of_mem_endDiscs hy
      exact ⟨_, h3, congrArg (Sigma.mk _) ((D.φ (endAt Ψ e)).left_inv h2)⟩
    k_cont := fun e => continuous_sigmaMk.comp_continuousOn ((D.φ (endAt Ψ e)).continuousOn_symm.mono fun w hw => mem_target_of_isDiscs D.discs (hf e) (mem_ball_zero_iff.1 hw))
    j_cont := continuousOn_endPt Ψ
    j_inj := injOn_endPt Ψ
    j_open := fun e U hU ho => isOpen_endPt Ψ e hU ho
    zero := fun e => by
      rw [endPt_zero]
      obtain ⟨h2, -⟩ := hD.coord _ (hf e)
      exact congrArg (Sigma.mk _) (by rw [← h2.2.1]; exact (D.φ (endAt Ψ e)).left_inv h2.1)
    ratio := hr
    cont := fun y hy => ContinuousAt.continuousWithinAt (hΘ y hy).le
    isOpen_dom := isOpen_dom_endDiscs D.gluing.discs ((finite_freeEnds β).subset D.ends) h0 (h1.trans D.r_lt.le) hG.pairs.c_lt
    isOpen_map := fun U hU ho => isOpen_iff_mem_nhds.2 (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← hΘ y (hU hy)]
      exact image_mem_map (ho.mem_nhds hy)) }

/-- The same for the coordinates of a field of discs. -/
theorem Decomposition.neckData {D : Decomposition ρ L db β α} (hσ : 0 ≤ σ) (hL : Real.exp (-2 * Real.pi * (L + 4)) < 1 / 25000) (hD : D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))))
    (hr : ∀ b z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz (q b)) {β' : Building H 3 (δ.δ 0).δ} (Ψ₀ : Building.Iso α β') :
    NeckData (endDiscs D.φ) D.𝔓 (D.r * Real.exp (-2 * Real.pi * (L + 4))) (fun y => Ψ₀.φ.φ (D.Θ y)) (Ψ₀.φ.φ '' D.R) (endAt Ψ) (endPt Ψ) (fun e w => ⟨e.1.1, (D.φ (endAt Ψ e)).symm w⟩) (Real.exp σ) (baseRad σ) :=
  Decomposition.HasRatio.neckData (fun e _ hw => Decomposition.exists_ratio_end hD hr e hw) hσ hL hD Ψ₀

end Ends

end SFT
