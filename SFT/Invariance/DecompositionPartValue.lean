import SFT.Invariance.DecompositionPart

/-!
# The value of the collar formula is the product over parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and §18.3.

Let `D` be an exact decomposition of a building `α` with one floor and without trivial cylinders, and `S_i` finitely many parts of `α` which cover `α`; they may overlap. `D` restricts to every `S_i` (`Decomposition.exists_part`).

* `PartOf.exists_isCoreForm_of_cover`: a form on `α` has forms on the cores of `D`, if its restrictions to all `S_i` have forms on the cores of the restricted decompositions.
* **`Decomposition.isCollarValue_of_cover`**: the value of the collar formula for `D` is the product of the values for the restrictions, if the functors at the pieces have this property.
* **`PartOf.discAlong`**: if `D` carries the discs `d₀` of `α`, and the restriction carries the discs `d₀'` of `S`, then these agree along the inclusion.
* `partOf_univ`, `PartOf.exists_discs`: the conditions can be met.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Decomposition

variable {K : Type} [Finite K] {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
  {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} {D : Decomposition ρ L d β α}

/-- The discs of the parts `W_k` are the discs of the buildings `β_b`. -/
def PartOf.Discs {K' : Type} {S : Set α.dom.S} {f : K' → K} {W : ∀ k, Set (β (f k)).dom.S} (P : D.PartOf S f W) (d' : K' → DiscFam δ) : Prop :=
  ∀ k, ∀ z ∈ (P.bld k).data.neg ∪ (P.bld k).data.pos, ∃ (h : CoordAt (P.bld k).dom z) (h' : CoordAt (β (f k)).dom (Building.partIncl (P.hW k) z)),
    d' k (P.bld k) z = Perturbation.DiscAt.mk h ∧ d (f k) (β (f k)) (Building.partIncl (P.hW k) z) = Perturbation.DiscAt.mk h' ∧ ∀ᶠ y in 𝓝 z, h'.1 (Building.partIncl (P.hW k) y) = h.1 y

/-! ## 1. Forms -/

section Cover

variable [HasProperEmbedding E Q] {ι : Type} {S : ι → Set α.dom.S} {K' : ι → Type} {f : ∀ i, K' i → K} {W : ∀ i k, Set (β (f i k)).dom.S} {d' : ∀ i, K' i → DiscFam δ}
  (P : ∀ i, D.PartOf (S i) (f i) (W i)) (hβ : ∀ b, (β b).IsPlain) (hρ : IsStraightening ρ) (hα : α.IsPlain) (hd : ∀ i, (P i).Discs (d' i)) (hD : D.IsExact N) (hL : 0 < L)

/-- **Forms on the cores of the parts give forms on the cores of `D`**, if the parts cover `α`. -/
theorem PartOf.exists_isCoreForm_of_cover (hS : ∀ x, ∃ i, x ∈ S i) {e : α.Forms} (h : ∀ i, ∃ eb, ((P i).restr hβ hρ hα (hd i) hD hL).IsCoreForm (resPart (P i).hS e) eb) : ∃ eb, D.IsCoreForm e eb := by
  refine (hD.exists_isCoreForm_iff hL hρ fun b => (hβ b).not_iface).2 fun x hx v => ?_
  obtain ⟨i, hi⟩ := hS x
  obtain ⟨x, rfl⟩ := (α.dom.range_incl (P i).hS.clopen).superset hi
  obtain ⟨eb, h1⟩ := h i
  have h2 := h1.off x (fun k y hy h3 => hx (f i k) _ (((P i).mem_restr_core hβ hρ hα (hd i) hD hL).1 hy) ?_) v
  · exact (resPart_eval (P i).hS e x v).symm.trans h2
  · have h4 : (⟨f i k, Building.partIncl ((P i).hW k) y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := core_shallow (by linarith) (((P i).mem_restr_core hβ hρ hα (hd i) hD hL).1 hy)
    exact ((P i).incl_restr hβ hρ hα (hd i) hD hL (p := ⟨k, y⟩) (hD.shallow_dom hL h4)).symm.trans (congrArg _ h3)

open Classical in
/-- **The value of the collar formula is the product over the parts.** The parts `S_i` cover `α`. For the forms `e_b` on the cores of a form `e` with the property `Z`, the product of the values at the pieces `β_b` is the product over `i` of the products over the pieces of `S_i`; if `e` does not have the property `Z`, it is `0`. -/
theorem isCollarValue_of_cover [Fintype K] [Fintype ι] [∀ i, Fintype (K' i)] (hS : ∀ x, ∃ i, x ∈ S i) {Λ : K → FormSpace δ → ℚ≥0} {Λ' : ∀ i, K' i → FormSpace δ → ℚ≥0} {e : α.Forms} {Z : Prop}
    (h0 : ¬ Z → ∀ eb, D.IsCoreForm e eb → ∏ b, Λ b (formClass (β b) (eb b)) = 0)
    (h1 : Z → ∀ eb, D.IsCoreForm e eb → ∏ b, Λ b (formClass (β b) (eb b)) = ∏ i, ∏ k, Λ' i k (formClass ((P i).bld k) (resPart ((P i).hW k) (eb (f i k)))))
    {v : ι → ℚ≥0} (hv : ∀ i, ((P i).restr hβ hρ hα (hd i) hD hL).IsCollarValue (Λ' i) (resPart (P i).hS e) (v i)) : D.IsCollarValue Λ e (if Z then ∏ i, v i else 0) := by
  constructor
  · intro eb h
    by_cases hZ : Z
    · rw [if_pos hZ, h1 hZ eb h]
      exact Finset.prod_congr rfl fun i _ => (hv i).1 _ ((P i).restr_isCoreForm hβ hρ hα (hd i) hD hL h)
    · rw [if_neg hZ, h0 hZ eb h]
  · intro h
    by_cases hZ : Z
    · rw [if_pos hZ]
      obtain ⟨i, hi⟩ : ∃ i, ¬ ∃ eb, ((P i).restr hβ hρ hα (hd i) hD hL).IsCoreForm (resPart (P i).hS e) eb := by
        by_contra h2
        push Not at h2
        exact h (PartOf.exists_isCoreForm_of_cover P hβ hρ hα hd hD hL hS h2)
      exact Finset.prod_eq_zero (Finset.mem_univ i) ((hv i).2 hi)
    · rw [if_neg hZ]

end Cover

/-! ## 2. Discs -/

/-- **`Θ` is a local isomorphism at a free end without a partner.** -/
theorem isLocalHolIso_end (D : Decomposition ρ L d β α) {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) (h : e ∉ D.𝔓.A) : IsLocalHolIso (β e.1).dom α.dom (fun y => D.Θ ⟨e.1, y⟩) e.2 := by
  have h1 : ∀ p ∈ (endDiscs D.φ).D e, ∀ e' ∈ D.𝔓.A, p ∉ (endDiscs D.φ).D e' := fun p hp e' he' hp' => h ((D.discs.disj _ he _ (D.ends he') _ hp hp').symm ▸ he')
  have h2 : ∀ p ∈ (endDiscs D.φ).D e, p ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := fun p hp => ⟨mem_univ _, fun e' he' _ hp' => absurd hp' (h1 p hp e' he')⟩
  have h3 : Sigma.mk e.1 ⁻¹' (endDiscs D.φ).D e ∈ 𝓝 e.2 := (((isTop_endDiscs D.discs).isOpen e he).preimage continuous_sigmaMk).mem_nhds (PartOf.self_mem_disc (D := D) he).1
  refine ⟨?_, _, h3, fun y hy z hz hyz => ?_⟩
  · filter_upwards [h3] with y hy using D.hol _ _ (h2 _ hy)
  · rcases (D.gluing.eq_iff _ (h2 _ hy) _ (h2 _ hz)).1 hyz with h4 | ⟨e', he', h4⟩
    · exact eq_of_heq (Sigma.mk.inj h4).2
    · exact absurd h4.2.1.1 (h1 _ hy e' he')

/-- **The discs of `α` at the ends of `S` are the discs of `S`**, if both are carried by the decompositions. -/
theorem PartOf.discAlong {K' : Type} {S : Set α.dom.S} {f : K' → K} {W : ∀ k, Set (β (f k)).dom.S} {d' : K' → DiscFam δ} (P : D.PartOf S f W) (hβ : ∀ b, (β b).IsPlain) (hρ : IsStraightening ρ) (hα : α.IsPlain) (hd : P.Discs d') (hD : D.IsExact N) (hL : 0 < L)
    {d₀ d₀' : DiscFam δ} (h : D.CarriesDiscs d₀) (h' : (P.restr hβ hρ hα hd hD hL).CarriesDiscs d₀') {x : (Building.part P.hS).dom.S} (hx : x ∈ (Building.part P.hS).data.neg ∪ (Building.part P.hS).data.pos) :
    ∃ (w : CoordAt (Building.part P.hS).dom x) (w' : CoordAt α.dom (Building.partIncl P.hS x)), d₀' (Building.part P.hS) x = Perturbation.DiscAt.mk w ∧ d₀ α (Building.partIncl P.hS x) = Perturbation.DiscAt.mk w' ∧ ∀ᶠ y in 𝓝 x, w'.1 (Building.partIncl P.hS y) = w.1 y := by
  have : Finite K' := Finite.of_injective f P.inj
  have hE := P.restr_isExact hβ hρ hα hd hD hL
  obtain ⟨k, ζ, hζ, h1, rfl⟩ : ∃ k ζ, ζ ∈ (P.bld k).data.neg ∪ (P.bld k).data.pos ∧ (⟨k, ζ⟩ : Σ k, (P.bld k).dom.S) ∉ (P.restr hβ hρ hα hd hD hL).𝔓.A ∧ (P.restr hβ hρ hα hd hD hL).Θ ⟨k, ζ⟩ = x := by
    rcases hE.exists_free x hx with ⟨k, ζ, a1, a2, a3⟩ | ⟨x', -, a1, a2⟩
    · exact ⟨k, ζ, a1, a2, (hα.part P.hS).cylJoined_eq a3⟩
    · exact absurd ((hα.part P.hS).cylJoined_eq a2).symm a1
  have he' : P.j ⟨k, ζ⟩ ∈ freeEnds β := (P.free_iff hβ ⟨k, ζ⟩).2 hζ
  have h2 : P.j ⟨k, ζ⟩ ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := ⟨mem_univ _, fun e he _ hp => h1 (show P.j ⟨k, ζ⟩ ∈ D.𝔓.A from (D.discs.disj _ he' _ (D.ends he) _ (PartOf.self_mem_disc (D := D) he').1 hp).symm ▸ he) |>.elim⟩
  have h3 := P.incl_restr hβ hρ hα hd hD hL h2
  have h4 : D.Θ (P.j ⟨k, ζ⟩) ∈ α.data.neg ∪ α.data.pos := h3 ▸ (hα.free_part P.hS _).2 hx
  obtain ⟨g, g', b1, b2, b3⟩ := h (f k) (Building.partIncl (P.hW k) ζ) he' h1 h4
  obtain ⟨t, t', c1, c2, c3⟩ := h' k ζ hζ h1 hx
  obtain ⟨s, s', e1, e2, e3⟩ := hd k ζ hζ
  obtain ⟨c, hc, q1⟩ := Perturbation.DiscAt.mk_eq.1 (b1.symm.trans e2)
  obtain ⟨c', hc', q2⟩ := Perturbation.DiscAt.mk_eq.1 (e1.symm.trans c1)
  obtain ⟨w', hw1, hw2⟩ : ∃ w' : CoordAt α.dom (Building.partIncl P.hS ((P.restr hβ hρ hα hd hD hL).Θ ⟨k, ζ⟩)), d₀ α (Building.partIncl P.hS ((P.restr hβ hρ hα hd hD hL).Θ ⟨k, ζ⟩)) = Perturbation.DiscAt.mk w' ∧ w'.1 = g'.1 := by
    rw [h3]; exact ⟨g', b2, rfl⟩
  have hi := agree_part P.hS
  have hj := agree_part (P.hW k)
  obtain ⟨χ, hχ, hw3⟩ := w'.2
  obtain ⟨ψ, hψ, hψ2, -⟩ := hi.emb.exists_pull hχ
  refine ⟨CoordAt.ofChart hψ, w', c2.trans (Perturbation.DiscAt.mk_eq.2 ?_).symm, hw1, ?_⟩
  · -- near `ζ` the two coordinates differ by a constant
    have hl := isLocalHolIso_end (P.restr hβ hρ hα hd hD hL) (e := ⟨k, ζ⟩) hζ h1
    obtain ⟨o, o1, o2, -⟩ := hl.exists_local_homeo
    have o3 : Tendsto o.symm (𝓝 (o ζ)) (𝓝 ζ) := o.tendsto_symm o1
    have o4 : (P.restr hβ hρ hα hd hD hL).Θ ⟨k, ζ⟩ = o ζ := (o2 ζ).symm
    have key : ∀ᶠ y in 𝓝 ζ, ψ ((P.restr hβ hρ hα hd hD hL).Θ ⟨k, y⟩) = c * c' * t'.1 ((P.restr hβ hρ hα hd hD hL).Θ ⟨k, y⟩) := by
      have hc1 : Tendsto (fun y => Building.partIncl P.hS ((P.restr hβ hρ hα hd hD hL).Θ ⟨k, y⟩)) (𝓝 ζ) (𝓝 (Building.partIncl P.hS ((P.restr hβ hρ hα hd hD hL).Θ ⟨k, ζ⟩))) :=
        (hi.emb.emb.continuous.tendsto _).comp hl.mdifferentiableAt.continuousAt
      have hc2 : Tendsto (Building.partIncl (P.hW k)) (𝓝 ζ) (𝓝 (Building.partIncl (P.hW k) ζ)) := hj.emb.emb.continuous.tendsto _
      filter_upwards [hc1.eventually hw3, hc2.eventually b3, hc2.eventually q1, e3, q2, c3, hc2.eventually (PartOf.eventually_dom h2)] with y a1 a2 a3 a4 a5 a6 a7
      have a8 := P.incl_restr hβ hρ hα hd hD hL (p := ⟨k, y⟩) a7
      have a9 : D.Θ (P.j ⟨k, y⟩) = D.Θ ⟨f k, Building.partIncl (P.hW k) y⟩ := rfl
      rw [hψ2, ← a1, hw2, a8, a9, a2, a3, a4, a5, a6, mul_assoc]
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    have o5 := o3.eventually key
    rw [← o4] at o5
    filter_upwards [o5, (o4 ▸ o.eventually_right_inverse' o1 : ∀ᶠ y in 𝓝 ((P.restr hβ hρ hα hd hD hL).Θ ⟨k, ζ⟩), o (o.symm y) = y)] with y a1 a2
    rw [← o2, a2] at a1
    exact a1
  · filter_upwards [(hi.emb.emb.continuous.tendsto _).eventually hw3] with y hy
    exact hy.trans (hψ2 y).symm

/-! ## 3. The conditions can be met -/

/-- **The whole building is a part of itself.** -/
theorem partOf_univ (hα : α.IsPlain) (hβ : ∀ b, (β b).IsPlain) : D.PartOf univ (id : K → K) fun _ => univ := by
  have key : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsPlain → γ.data.IsPart univ 0 0 := fun γ hγ => by
    have hf : ∀ y, γ.data.floor y = 0 := fun y => Nat.le_zero.1 ((γ.isBuilding.floor_le y).trans hγ.top.le)
    refine ⟨isClopen_univ, fun _ _ _ _ => mem_univ _, le_rfl, fun _ _ => Nat.zero_le _, fun x _ => (hf x).le, fun z _ _ _ => hf z, fun z _ _ _ => hf z, fun j _ hj => ?_⟩
    obtain ⟨x, -, hx⟩ := γ.isBuilding.nontrivial 0 (Nat.zero_le _)
    exact ⟨x, mem_univ _, (hf x).trans (Nat.le_zero.1 hj).symm, hx⟩
  exact ⟨key α hα, injective_id, fun b => key _ (hβ b), fun p _ => iff_of_true (mem_univ _) ⟨p.1, p.2, mem_univ _, rfl⟩⟩

open Classical in
/-- **There are discs of the parts which agree with the discs of the `β_b`.** -/
theorem PartOf.exists_discs {K' : Type} {S : Set α.dom.S} {f : K' → K} {W : ∀ k, Set (β (f k)).dom.S} (P : D.PartOf S f W) (d₁ : DiscFam δ) : ∃ d' : K' → DiscFam δ, P.Discs d' := by
  have h1 : ∀ k (z : (P.bld k).dom.S), ∃ c : Perturbation.DiscAt (P.bld k).dom z, ∃ (h : CoordAt (P.bld k).dom z) (h' : CoordAt (β (f k)).dom (Building.partIncl (P.hW k) z)),
      c = Perturbation.DiscAt.mk h ∧ d (f k) (β (f k)) (Building.partIncl (P.hW k) z) = Perturbation.DiscAt.mk h' ∧ ∀ᶠ y in 𝓝 z, h'.1 (Building.partIncl (P.hW k) y) = h.1 y := fun k z => by
    have hj := agree_part (P.hW k)
    obtain ⟨h', hh'⟩ := Quotient.exists_rep (d (f k) (β (f k)) (Building.partIncl (P.hW k) z))
    obtain ⟨χ, hχ, hw⟩ := h'.2
    obtain ⟨ψ, hψ, hψ2, -⟩ := hj.emb.exists_pull hχ
    exact ⟨_, CoordAt.ofChart hψ, h', rfl, hh'.symm, ((hj.emb.emb.continuous.tendsto _).eventually hw).mono fun y hy => hy.trans (hψ2 y).symm⟩
  choose c hc using h1
  refine ⟨fun k γ => if h : γ = P.bld k then h ▸ c k else d₁ γ, fun k z _ => ?_⟩
  obtain ⟨h, h', a1, a2, a3⟩ := hc k z
  exact ⟨h, h', (congrFun (dif_pos rfl) z).trans a1, a2, a3⟩

end Decomposition

end SFT
