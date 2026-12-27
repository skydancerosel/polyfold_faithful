import SFT.Perturbation.DecompositionNearId
import SFT.Perturbation.InductionStepBasics

/-!
# Equivalent decompositions give the same collar formula

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3 and D1.4.

* `Decomposition.Equiv D D' Ξ`: isomorphisms of the pieces of two decompositions, of `α` and of `α'`, which carry the cores to the cores and `Θ` to `Θ'`, up to the isomorphism `Ξ : α ≅ α'`.
* `Decomposition.Equiv.isCoreForm`: the forms `e|_b` correspond to each other.
* **`Decomposition.Equiv.isCollarValue`**: the collar formula has the same value for both.
* `UniqueNearId`: the uniqueness of the exact decompositions near the identity, as a statement.
* **`collar_unique_of_uniqueNearId`**: with it, two functors which are given near `p` by the collar formula, for decompositions near the identity, agree near `p`; `collarUnique_of_uniqueNearId`: this is `CollarUnique`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {K : Type}
  {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β β' : K → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ}

/-! ## 1. Equivalent decompositions -/

/-- The cores lie in the part of the pieces on which `Θ` is defined, since the necks are long. -/
theorem Decomposition.IsExact.core_subset {D : Decomposition ρ L d β α} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} (h : D.IsExact N) (hL : 0 ≤ L) {b : K} {y : (β b).dom.S} (hy : y ∈ D.core b) :
    (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := by
  refine ⟨mem_univ _, fun e he _ hp => (h.long e he).trans_le ?_⟩
  have h1 := hy e (D.ends he) hp
  have h2 : Real.exp (-2 * Real.pi * (L + 4)) ≤ Real.exp (-2 * Real.pi * L) := Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h3 : Real.exp (-2 * Real.pi * (L + 4)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have h4 := Real.exp_pos (-2 * Real.pi * (L + 4))
  have h5 : D.r * Real.exp (-2 * Real.pi * (L + 4)) ≤ 1 := (mul_le_mul D.r_lt.le h3 h4.le zero_le_one).trans_eq (one_mul 1)
  calc (D.r * Real.exp (-2 * Real.pi * (L + 4))) ^ 2 = (D.r * Real.exp (-2 * Real.pi * (L + 4))) * (D.r * Real.exp (-2 * Real.pi * (L + 4))) := sq _
    _ ≤ (D.r * Real.exp (-2 * Real.pi * (L + 4))) * 1 := mul_le_mul_of_nonneg_left h5 (mul_pos D.r_pos h4).le
    _ ≤ D.r * ‖(endDiscs D.φ).h e ⟨b, y⟩‖ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (h2.trans h1) D.r_pos.le

/-- **Two decompositions are equivalent over `Ξ : α ≅ α'`**: there are isomorphisms `β_b ≅ β'_b` which carry the cores to the cores, and `Θ` to `Θ'` near the cores. -/
structure Decomposition.Equiv (D : Decomposition ρ L d β α) (D' : Decomposition ρ L d β' α') (Ξ : Building.Iso α α') where
  Φ : ∀ b, Building.Iso (β b) (β' b)
  core : ∀ b, ∀ y, (Φ b).φ.φ y ∈ D'.core b ↔ y ∈ D.core b
  comp : ∀ b, ∀ y ∈ D.core b, ∀ᶠ y' in 𝓝 y, D'.Θ ⟨b, (Φ b).φ.φ y'⟩ = Ξ.φ.φ (D.Θ ⟨b, y'⟩)

variable [HasProperEmbedding E Q]

theorem Building.Iso.actCLE_eval {γ γ' : Building H 3 (δ.δ 0).δ} (f : Building.Iso γ γ') (e : γ.Forms) (y : γ'.dom.S) (v : E2) : (f.actCLE e).eval y v = e.eval (f.φ.symm.φ y) (f.φ.symm.D y v) := rfl

namespace Decomposition.Equiv

variable {D : Decomposition ρ L d β α} {D' : Decomposition ρ L d β' α'} {Ξ : Building.Iso α α'}

/-- **The forms `e|_b` of equivalent decompositions correspond to each other.** -/
theorem isCoreForm (T : D.Equiv D' Ξ) (hD : ∀ b, ∀ y ∈ D.core b, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => D.Θ ⟨b, y⟩) y) {e : α.Forms} {eb : ∀ b, (β b).Forms} (h : D.IsCoreForm e eb) :
    D'.IsCoreForm (Ξ.actCLE e) fun b => (T.Φ b).actCLE (eb b) where
  core b y' hy' v := by
    obtain ⟨y, rfl⟩ := (T.Φ b).φ.surjective y'
    have hy := (T.core b y).1 hy'
    have e1 : D'.Θ ⟨b, (T.Φ b).φ.φ y⟩ = Ξ.φ.φ (D.Θ ⟨b, y⟩) := (T.comp b y hy).self_of_nhds
    have s1 : (T.Φ b).φ.symm.φ ((T.Φ b).φ.φ y) = y := (T.Φ b).φ.symm_φ_apply y
    -- near `Φ y`, `Θ' = Ξ ∘ Θ ∘ Φ⁻¹`
    have c1 : Tendsto (T.Φ b).φ.symm.φ (𝓝 ((T.Φ b).φ.φ y)) (𝓝 y) := by
      have := (T.Φ b).φ.symm.φ.continuous.tendsto ((T.Φ b).φ.φ y); rwa [s1] at this
    have e2 : (fun z => Ξ.φ.symm.φ (D'.Θ ⟨b, z⟩)) =ᶠ[𝓝 ((T.Φ b).φ.φ y)] fun z => D.Θ ⟨b, (T.Φ b).φ.symm.φ z⟩ := by
      filter_upwards [c1.eventually (T.comp b y hy)] with z hz
      have h2 : (T.Φ b).φ.φ ((T.Φ b).φ.symm.φ z) = z := (T.Φ b).φ.φ_symm_apply z
      rw [h2] at hz
      rw [hz, Ξ.φ.symm_φ_apply]
    have e3 : (fun z => D'.Θ ⟨b, z⟩) =ᶠ[𝓝 ((T.Φ b).φ.φ y)] fun z => Ξ.φ.φ (D.Θ ⟨b, (T.Φ b).φ.symm.φ z⟩) := by
      filter_upwards [e2] with z hz
      rw [← hz, Ξ.φ.φ_symm_apply]
    have d1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.Φ b).φ.symm.φ ((T.Φ b).φ.φ y) := (T.Φ b).φ.symm.φ.contMDiff.mdifferentiableAt (by simp)
    have d2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => D.Θ ⟨b, y⟩) ((T.Φ b).φ.symm.φ ((T.Φ b).φ.φ y)) := by rw [s1]; exact hD b y hy
    have d3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z => D'.Θ ⟨b, z⟩) ((T.Φ b).φ.φ y) :=
      (((Ξ.φ.φ.contMDiff.mdifferentiableAt (by simp)).comp _ (d2.comp _ d1)) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) _ _).congr_of_eventuallyEq e3
    have t1 := mfderiv_comp ((T.Φ b).φ.φ y) (g := Ξ.φ.symm.φ) (f := fun z => D'.Θ ⟨b, z⟩) (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (I'' := 𝓘(ℝ, E2)) (Ξ.φ.symm.φ.contMDiff.mdifferentiableAt (by simp)) d3
    have t2 := mfderiv_comp ((T.Φ b).φ.φ y) (g := fun y => D.Θ ⟨b, y⟩) (f := (T.Φ b).φ.symm.φ) (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (I'' := 𝓘(ℝ, E2)) d2 d1
    have t3 := t1.symm.trans ((Filter.EventuallyEq.mfderiv_eq e2).trans t2)
    have t4 := DFunLike.congr_fun t3 v
    rw [Building.Iso.actCLE_eval, Building.Iso.actCLE_eval]
    have hs : (T.Φ b).φ.symm.φ ((T.Φ b).φ.φ y) ∈ D.core b := by rw [s1]; exact hy
    rw [h.core b _ hs]
    refine Eq.trans ?_ (congrArg (fun w => e.eval (Ξ.φ.symm.φ (D'.Θ ⟨b, (T.Φ b).φ.φ y⟩)) w) t4.symm)
    have e4 : D.Θ ⟨b, (T.Φ b).φ.symm.φ ((T.Φ b).φ.φ y)⟩ = Ξ.φ.symm.φ (D'.Θ ⟨b, (T.Φ b).φ.φ y⟩) := by rw [s1, e1, Ξ.φ.symm_φ_apply]
    rw [e4]; rfl
  zero b y' hy' v := by
    obtain ⟨y, rfl⟩ := (T.Φ b).φ.surjective y'
    rw [Building.Iso.actCLE_eval]
    refine h.zero b _ ?_ _
    rw [(T.Φ b).φ.symm_φ_apply]
    exact fun h1 => hy' ((T.core b y).2 h1)
  off x' hx' v := by
    rw [Building.Iso.actCLE_eval]
    refine h.off _ (fun b y hy h1 => hx' b _ ((T.core b y).2 hy) ?_) _
    rw [(T.comp b y hy).self_of_nhds, h1, Ξ.φ.φ_symm_apply]

/-- The inverse equivalence. -/
def symm (T : D.Equiv D' Ξ) : D'.Equiv D Ξ.symm where
  Φ b := (T.Φ b).symm
  core b y := by
    obtain ⟨y, rfl⟩ := (T.Φ b).φ.surjective y
    change (T.Φ b).φ.symm.φ _ ∈ _ ↔ _
    rw [(T.Φ b).φ.symm_φ_apply, T.core]
  comp b y' hy' := by
    obtain ⟨y, rfl⟩ := (T.Φ b).φ.surjective y'
    have c1 : Tendsto (T.Φ b).φ.symm.φ (𝓝 ((T.Φ b).φ.φ y)) (𝓝 y) := by
      have := (T.Φ b).φ.symm.φ.continuous.tendsto ((T.Φ b).φ.φ y); rwa [(T.Φ b).φ.symm_φ_apply] at this
    filter_upwards [c1.eventually (T.comp b y ((T.core b y).1 hy'))] with z hz
    have h2 : (T.Φ b).φ.φ ((T.Φ b).φ.symm.φ z) = z := (T.Φ b).φ.φ_symm_apply z
    rw [h2] at hz
    change D.Θ ⟨b, (T.Φ b).φ.symm.φ z⟩ = Ξ.φ.symm.φ _
    rw [hz, Ξ.φ.symm_φ_apply]

/-- **The collar formula has the same value for equivalent decompositions.** -/
theorem isCollarValue [Fintype K] (T : D.Equiv D' Ξ) (hD : ∀ b, ∀ y ∈ D.core b, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => D.Θ ⟨b, y⟩) y)
    (hD' : ∀ b, ∀ y ∈ D'.core b, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => D'.Θ ⟨b, y⟩) y) {Λ : K → FormSpace δ → ℚ≥0} {e : α.Forms} {x : ℚ≥0} (h : D.IsCollarValue Λ e x) :
    D'.IsCollarValue Λ (Ξ.actCLE e) x := by
  have key : ∀ eb, D.IsCoreForm e eb → D'.IsCollarValue Λ (Ξ.actCLE e) x := fun eb hb => by
    have h1 := T.isCoreForm hD hb
    refine ⟨fun eb' hb' => ?_, fun h2 => absurd ⟨_, h1⟩ h2⟩
    rw [hb'.unique D' h1, h.1 eb hb]
    exact Finset.prod_congr rfl fun b _ => by rw [formClass_iso]
  by_cases hb : ∃ eb, D.IsCoreForm e eb
  · exact key _ hb.choose_spec
  · refine ⟨fun eb' hb' => absurd ?_ hb, fun _ => h.2 hb⟩
    have h1 := T.symm.isCoreForm hD' hb'
    have h2 : Ξ.symm.actCLE (Ξ.actCLE e) = e := by
      rw [← Building.Iso.actCLE_trans, show Ξ.trans Ξ.symm = Building.Iso.refl α from Building.Iso.ext (by ext x; exact Ξ.φ.symm_φ_apply x), Building.Iso.actCLE_refl]
    exact ⟨_, h2 ▸ h1⟩

end Decomposition.Equiv

/-- `Θ` is differentiable on the cores. -/
theorem Decomposition.IsExact.mdifferentiableAt {D : Decomposition ρ L d β α} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} (h : D.IsExact N) (hL : 0 ≤ L) (b : K) (y : (β b).dom.S) (hy : y ∈ D.core b) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => D.Θ ⟨b, y⟩) y := by
  obtain ⟨T, h1, -⟩ := D.hol b y (h.core_subset hL hy)
  exact h1.mdifferentiableAt

/-! ## 2. Uniqueness near the identity, and the collar formula -/

section Collar

variable [CompactSpace Q] (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ)

/-- **Uniqueness of the exact decompositions near the identity**, a statement: let `d_b` be fields of discs near the pieces of `p`. For full charts `X` at `p` and `X_b` at the pieces, with given isomorphisms, and for all large `σ` there are neighbourhoods `U_b` and a test `𝒩`, such that for all large `L` and all points `x` of `X` near the centre
two exact decompositions of buildings `α ≅ Ψ(x)` and `α' ≅ Ψ(x)`, with parameters in `U_b` and near the identity for `𝒩`, are equivalent. It is not proved here.

*The hypotheses are needed.* That the `d_b` are fields of discs: otherwise `d_b` could take two values at two buildings `β`, `β'` which arise from one `α` by straightening in two different coordinates, and both would be pieces of `α`. The straightening `stdRho` commutes with rotations; the coordinates are unique only up to a factor of absolute value `1`. -/
def UniqueNearId : Prop :=
  ∀ V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) →
  ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
      ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α)
        (α' : Building H 3 (δ.δ 0).δ) (Ψ₀' : Building.Iso α' (X.glued x hx)) (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (D' : Decomposition stdRho L db β' α'),
        (∀ b, q b ∈ U b) → (∀ b, q' b ∈ U b) → D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb b) (db b) σ (q' b) (hq' b))) →
        D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → D'.IsNearId Φ Φb 𝒩 Ψ₀' Ψ' → Nonempty (D.Equiv D' (Ψ₀.trans Ψ₀'.symm))

variable {p db}

/-- **The collar formula determines the functor near `p`**, if the decompositions are near the identity and unique (`UniqueNearId`). No permutation of the pieces and no automorphism of `p` occurs, since both decompositions belong to the same point of the chart `X`. -/
theorem collar_unique_of_uniqueNearId (hU : UniqueNearId p db) {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b) {Λb : p.floorPieces → FormSpace δ → ℚ≥0} {Λ Λ' : FormSpace δ → ℚ≥0}
    (h : IsCollarAt stdRho p db Λb Λ) (h' : IsCollarAt stdRho p db Λb Λ') :
    ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧ ∀ w, formBase w ∈ V → Λ w = Λ' w := by
  obtain ⟨X, hX, ⟨Φ⟩⟩ := SFT.Perturbation.exists_center p
  choose Xb hf hi using fun b => SFT.Perturbation.exists_center (p.piece b)
  have Φb := fun b => (hi b).some
  obtain ⟨σ, h1, h2, h3⟩ := ((hU V hd hV X Xb Φ Φb hX hf).and ((h X Xb Φ Φb hX hf).and (h' X Xb Φ Φb hX hf))).exists
  obtain ⟨U, hUn, 𝒩, h4⟩ := h1
  obtain ⟨L, h5, h6, h7, hL⟩ := (h4.and ((h2 U hUn 𝒩).and ((h3 U hUn 𝒩).and (eventually_ge_atTop (0 : ℝ))))).exists
  obtain ⟨r, r1, r2⟩ := Metric.eventually_nhds_iff_ball.1 (h5.and (h6.and h7))
  obtain ⟨W, w1, w2, w3⟩ := ChartData.exists_nhds_ball hX r1
  refine ⟨W, w1, ?_, fun w hw => ?_⟩
  · rw [show buildingClass δ p = buildingClass δ (X.glued X.center X.center_mem) from (buildingClass_eq_iff none).2 ⟨Φ⟩]; exact w2
  obtain ⟨γ, e, rfl⟩ := exists_formClass w
  obtain ⟨x, hx, h8, ⟨f⟩⟩ := w3 γ hw
  obtain ⟨u1, u2, u3⟩ := r2 x h8
  obtain ⟨α, Ψ₀, q, hq, β, Ψ, a1, D, a2, a3, a4⟩ := u2 hx
  obtain ⟨α', Ψ₀', q', hq', β', Ψ', b1, D', b2, b3, b4⟩ := u3 hx
  obtain ⟨T⟩ := u1 hx α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' a1 b1 a2 b2 a3 b3
  have c1 := T.isCollarValue (a2.mdifferentiableAt hL) (b2.mdifferentiableAt hL) (a4 ((f.trans Ψ₀.symm).actCLE e))
  have c2 := b4 ((Ψ₀.trans Ψ₀'.symm).actCLE ((f.trans Ψ₀.symm).actCLE e))
  have c3 := (D'.existsUnique_collarValue Λb _).unique c1 c2
  rwa [formClass_iso, formClass_iso, formClass_iso] at c3

/-- **`CollarUnique` follows from the uniqueness of the decompositions near the identity.** The fields `d_b` of the keys of the parts of a product of solutions are fields of discs near the pieces, by the induction hypothesis. -/
theorem collarUnique_of_uniqueNearId {K : Type} [DataKeys δ K] {R : CRRep δ} (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ), UniqueNearId p db) : CollarUnique K R := by
  intro hc 𝒟 a h𝒟 p t hp Λ Λ' h h'
  letI := DataKeys.part a p
  obtain ⟨h1, h2, -, h3⟩ := mem_prodSols.1 hp
  have h4 : ∀ b, ¬ DataKeys.IsEmpty (δ := δ) (DataKeys.key a p b) := fun b hb => by
    have h5 := h3 b
    rw [h𝒟.1 _ hb, ClassData.sols_empty] at h5; exact h5
  have h5 : ∀ b, ∃ V, IsDiscField V (𝒟 (DataKeys.key a p b)).d ∧ p.piece b ∈ V := fun b => by
    obtain ⟨V, v1, v2⟩ := (h𝒟.2 _ (h4 b) (DataKeys.key_lt' hc h1 h2 h4 b)).disc (DataKeys.free_key a p h1 b)
    exact ⟨V, v1, v2 _ ⟨_, h3 b, rfl⟩⟩
  choose V v1 v2 using h5
  exact collar_unique_of_uniqueNearId (hU p _) v1 v2 h h'

end Collar

end SFT
