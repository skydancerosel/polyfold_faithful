import SFT.Perturbation.InductionCompose
import SFT.Perturbation.CoherentDiscsUnique

/-!
# The coordinates at the free punctures of a composed decomposition

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C5, D1.7.

Let `α` be decomposed into the pieces `y_c`, and the `y_c` into the pieces `β_{c,b}`, with fields `d'_c` which are carried by the inner decompositions.

* `NestedPair.mem_pairs_iff`: an end of a piece `β_{c,b}` is paired in the composition if and only if it is paired in the decomposition of `y_c`, or its image is paired in the decomposition of `α`.
* `NestedPair.Θ_disc`: on the discs at the ends which are not paired the map of the composition is `Θ' ∘ Θ_c`.
* **`NestedPair.comp_carriesDiscs`**: the composition carries a field `d₀` if and only if the outer decomposition does.
* **`Decomposition.exists_composed_discs`**: the composition of `Decomposition.exists_composed`, with these properties.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace NestedPair

variable {C : Type} {K : C → Type} {ρ : EndStraightening H} {L L' : ℝ} {d' : C → DiscFam δ} {d : ∀ c, K c → DiscFam δ} {β : ∀ c, K c → Building H 3 (δ.δ 0).δ} {y : C → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
  [Finite C] [∀ c, Finite (K c)] {P : NestedPair ρ L L' d' d β y α}

/-- **The paired ends of the composition.** -/
theorem mem_pairs_iff {c : C} {b : K c} {ζ : (β c b).dom.S} (hζ : ζ ∈ (β c b).data.neg ∪ (β c b).data.pos) :
    (⟨⟨c, b⟩, ζ⟩ : Pt β) ∈ P.comp.𝔓.A ↔ (⟨b, ζ⟩ : Σ b, (β c b).dom.S) ∈ (P.inn c).𝔓.A ∨ (⟨c, (P.inn c).Θ ⟨b, ζ⟩⟩ : Σ c, (y c).dom.S) ∈ P.out.𝔓.A := by
  by_cases h : (⟨b, ζ⟩ : Σ b, (β c b).dom.S) ∈ (P.inn c).𝔓.A
  · exact iff_of_true (Or.inl h) (Or.inl h)
  have hF : (⟨⟨c, b⟩, ζ⟩ : Pt β) ∈ P.F := ⟨hζ, h⟩
  constructor
  · rintro (h1 | h1)
    · exact absurd h1 h
    · exact Or.inr (π_F hF ▸ h1.2)
  · rintro (h1 | h1)
    · exact absurd h1 h
    · refine Or.inr ⟨hF, ?_⟩
      rw [π_F hF]; exact h1

/-- **The map of the composition on the discs at the ends which are not paired.** -/
theorem Θ_disc {e p : Pt β} (he : e ∈ P.F) (hA : P.π e ∉ P.out.𝔓.A) (hp : p ∈ (endDiscs P.φ).D e) : P.comp.Θ p = P.out.Θ ⟨p.1.1, (P.inn p.1.1).Θ (inner p)⟩ := by
  have h1 : P.π p = ⟨p.1.1, (P.inn p.1.1).Θ (inner p)⟩ := congrArg (Sigma.mk p.1.1) (P.Θc_of_notMem (F_notMem he hp))
  rw [← h1]
  refine IsEndGluing.deepMap_of_not_deep fun e' ⟨he', h1, h2, h3, h4⟩ => hA ?_
  obtain ⟨e₂, he₂, rfl⟩ := exists_F (P := P) (P.out.ends he')
  have h5 := back_F he₂ (F_dom he hp) h2
  rwa [P.isDiscs.disj e he.1 e₂ he₂.1 p hp h5]

/-- **The composition carries a field if and only if the outer decomposition does**, for fields `d'_c` which are carried by the inner decompositions. -/
theorem comp_carriesDiscs (hin : ∀ c, (P.inn c).CarriesDiscs (d' c)) {d₀ : DiscFam δ} : P.comp.CarriesDiscs d₀ ↔ P.out.CarriesDiscs d₀ := by
  -- the maps near an end which is not paired
  have near : ∀ {c : C} {b : K c} {ζ : (β c b).dom.S} (_ : ζ ∈ (β c b).data.neg ∪ (β c b).data.pos) (_ : (⟨⟨c, b⟩, ζ⟩ : Pt β) ∉ P.comp.𝔓.A),
      ∀ᶠ y in 𝓝 ζ, P.comp.Θ ⟨⟨c, b⟩, y⟩ = P.out.Θ ⟨c, (P.inn c).Θ ⟨b, y⟩⟩ := fun {c b ζ} hζ hA => by
    have h1 := fun h => hA ((mem_pairs_iff hζ).2 h)
    have hF : (⟨⟨c, b⟩, ζ⟩ : Pt β) ∈ P.F := ⟨hζ, fun h => h1 (Or.inl h)⟩
    have h2 : {y : (β c b).dom.S | (⟨⟨c, b⟩, y⟩ : Pt β) ∈ (endDiscs P.φ).D ⟨⟨c, b⟩, ζ⟩} ∈ 𝓝 ζ :=
      (((isTop_endDiscs P.isDiscs).isOpen _ hF.1).preimage (continuous_sigmaMk (σ := fun i => (piece β i).dom.S))).mem_nhds (P.self_mem_disc hF.1).1
    filter_upwards [h2] with y hy using Θ_disc hF (by rw [π_F hF]; exact fun h => h1 (Or.inr h)) hy
  constructor
  · intro hc c ζ' hζ' hA' hfree
    obtain ⟨⟨⟨c₁, b⟩, ζ⟩, hF, h1⟩ := exists_F (P := P) (e' := ⟨c, ζ'⟩) hζ'
    rw [π_F hF] at h1
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h1
    change c₁ = c at h1
    subst h1
    obtain rfl := eq_of_heq h2
    have hA : (⟨⟨c₁, b⟩, ζ⟩ : Pt β) ∉ P.comp.𝔓.A := fun h => ((mem_pairs_iff hF.1).1 h).elim hF.2 hA'
    have hn := near hF.1 hA
    have e0 : P.comp.Θ ⟨⟨c₁, b⟩, ζ⟩ = P.out.Θ ⟨c₁, (P.inn c₁).Θ ⟨b, ζ⟩⟩ := hn.self_of_nhds
    obtain ⟨h, h', a1, a2, a3⟩ := hc ⟨c₁, b⟩ ζ hF.1 hA (e0 ▸ hfree)
    obtain ⟨k, k', b1, b2, b3⟩ := hin c₁ b ζ hF.1 hF.2 hζ'
    obtain ⟨c₀, h0, b4⟩ := DiscAt.mk_eq.1 (a1.symm.trans b1)
    obtain ⟨m, m1, m2⟩ := CoordAt.exists_smul k' h0
    have key : ∀ x₀, P.comp.Θ ⟨⟨c₁, b⟩, ζ⟩ = x₀ → ∃ h'' : CoordAt α.dom x₀, d₀ α x₀ = Perturbation.DiscAt.mk h'' ∧ h''.1 = h'.1 := by
      rintro _ rfl; exact ⟨h', a2, rfl⟩
    obtain ⟨m', m3, m4⟩ := key _ e0
    refine ⟨m, m', b2.trans m1.symm, m3, ?_⟩
    refine (P.inn c₁).eventually_of_Θ (e := ⟨b, ζ⟩) hF.1 hF.2 (P := fun z => m'.1 (P.out.Θ ⟨c₁, z⟩) = m.1 z) ?_
    have t1 := ((P.inn c₁).isLocalHolIso_disc (e := ⟨b, ζ⟩) hF.1 hF.2 ((P.inn c₁).self_mem_disc hF.1)).mdifferentiableAt.continuousAt
    filter_upwards [hn, a3, b3, b4, t1.eventually m2] with y q1 q2 q3 q4 q5
    rw [q5, m4, ← q1, q2, q3]
    exact q4
  · rintro ho ⟨c, b⟩ ζ hζ hA hfree
    have h1 := fun h => hA ((mem_pairs_iff hζ).2 h)
    have hF : (⟨⟨c, b⟩, ζ⟩ : Pt β) ∈ P.F := ⟨hζ, fun h => h1 (Or.inl h)⟩
    have hn := near hζ hA
    have e0 : P.comp.Θ ⟨⟨c, b⟩, ζ⟩ = P.out.Θ ⟨c, (P.inn c).Θ ⟨b, ζ⟩⟩ := hn.self_of_nhds
    have hζ' : (P.inn c).Θ ⟨b, ζ⟩ ∈ (y c).data.neg ∪ (y c).data.pos := by
      have h2 := π_mem hF
      rwa [π_F hF] at h2
    obtain ⟨k, k', b1, b2, b3⟩ := hin c b ζ hζ hF.2 hζ'
    obtain ⟨m, m', a1, a2, a3⟩ := ho c _ hζ' (fun h => h1 (Or.inr h)) (e0 ▸ hfree)
    obtain ⟨c₀, h0, b4⟩ := DiscAt.mk_eq.1 (b2.symm.trans a1)
    obtain ⟨m₁, m1, m2⟩ := CoordAt.exists_smul m' h0
    have key : ∀ x₀, P.out.Θ ⟨c, (P.inn c).Θ ⟨b, ζ⟩⟩ = x₀ → ∃ h'' : CoordAt α.dom x₀, d₀ α x₀ = Perturbation.DiscAt.mk h'' ∧ h''.1 = m₁.1 := by
      rintro _ rfl; exact ⟨m₁, a2.trans m1.symm, rfl⟩
    obtain ⟨m₂, m3, m4⟩ := key _ e0.symm
    refine ⟨k, m₂, b1, m3, ?_⟩
    have t1 := ((P.inn c).isLocalHolIso_disc (e := ⟨b, ζ⟩) hζ hF.2 ((P.inn c).self_mem_disc hζ)).mdifferentiableAt.continuousAt
    have t2 := (P.out.isLocalHolIso_disc (e := ⟨c, (P.inn c).Θ ⟨b, ζ⟩⟩) hζ' (fun h => h1 (Or.inr h)) (P.out.self_mem_disc (e := ⟨c, (P.inn c).Θ ⟨b, ζ⟩⟩) hζ')).mdifferentiableAt.continuousAt
    filter_upwards [hn, b3, t1.eventually (a3.and b4), t1.eventually (t2.eventually m2)] with y q1 q2 ⟨q3, q4⟩ q5
    rw [m4, q1, q5, q3, ← q2]
    exact q4.symm

end NestedPair

namespace Decomposition

/-- The coordinates of a natural field at the image of a free puncture under an isomorphism. -/
theorem _root_.SFT.Perturbation.Natural.exists_push {V : Set (Building H 3 (δ.δ 0).δ)} {d₀ : DiscFam δ} (hd : Natural V d₀) {α α' : Building H 3 (δ.δ 0).δ} (f : Building.Iso α α') (hα : α ∈ V) {x : α.dom.S} (hx : x ∈ α.data.neg ∪ α.data.pos) {h : CoordAt α.dom x} (hh : d₀ α x = Perturbation.DiscAt.mk h) :
    ∃ h' : CoordAt α'.dom (f.φ.φ x), d₀ α' (f.φ.φ x) = Perturbation.DiscAt.mk h' ∧ ∀ᶠ y in 𝓝 x, h'.1 (f.φ.φ y) = h.1 y := by
  obtain ⟨k, hk⟩ := Quotient.exists_rep (d₀ α' (f.φ.φ x))
  have hk : d₀ α' (f.φ.φ x) = Perturbation.DiscAt.mk k := hk.symm
  have h1 := hd α α' f hα x hx
  rw [hk, DiscAt.pull_mk, hh] at h1
  obtain ⟨c, hc, h2⟩ := DiscAt.mk_eq.1 h1
  obtain ⟨k', k1, k2⟩ := CoordAt.exists_smul k (inv_ne_zero hc)
  refine ⟨k', hk.trans k1.symm, ?_⟩
  filter_upwards [(f.φ.φ.continuous.tendsto x).eventually k2, h2] with y q1 q2
  rw [q1, show k.1 (f.φ.φ y) = c * h.1 y from q2, inv_mul_cancel_left₀ hc]

/-- **The coordinates are carried to those of a natural field** also after an isomorphism of the glued building. -/
theorem mapIso_carriesDiscs {K : Type} [Finite K] {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} {D : Decomposition ρ L d β α}
    (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hα : α.IsPlain) (f : Building.Iso α α') {V : Set (Building H 3 (δ.δ 0).δ)} {d₀ : DiscFam δ} (hd : Natural V d₀) (hV : α ∈ V) (h : D.CarriesDiscs d₀) : (D.mapIso hD hL hρ hα f).CarriesDiscs d₀ := by
  intro b ζ hζ hA hfree
  have hfree : D.Θ ⟨b, ζ⟩ ∈ α.data.neg ∪ α.data.pos := (f.mem_free _).1 hfree
  obtain ⟨k, k', a1, a2, a3⟩ := h b ζ hζ hA hfree
  obtain ⟨m, m1, m2⟩ := hd.exists_push f hV hfree a2
  refine ⟨k, m, a1, m1, ?_⟩
  have t1 := (D.isLocalHolIso_disc (e := ⟨b, ζ⟩) hζ hA (D.self_mem_disc hζ)).mdifferentiableAt.continuousAt
  filter_upwards [t1.eventually m2, a3] with y q1 q2 using q1.trans q2

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- **The composition**, as in `exists_composed`, together with the ends: the discs of the composition are those of the inner decompositions, an end is paired if and only if it is paired in the inner decomposition or its image is paired in the outer one, `Θ''` is `Θ' ∘ g_c ∘ Θ_c` also on the whole discs at the ends which are
not paired, and if the inner decompositions carry the fields `d'_c`, then the composition carries the same fields as the outer decomposition. -/
theorem exists_composed_discs {C : Type} [Fintype C] {K : C → Type} [∀ c, Fintype (K c)] {L L' : ℝ} (hL : 0 < L) (hLL : L + 2 ≤ L') {d' : C → DiscFam δ} {y y' : C → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {D' : Decomposition stdRho L' d' y α} {Nout : ∀ c, ∀ x : (y c).dom.S, Set (CoordAt (y c).dom x)} (hD' : D'.IsExact Nout)
    {d : ∀ c, K c → DiscFam δ} {β : ∀ c, K c → Building H 3 (δ.δ 0).δ} {D : ∀ c, Decomposition stdRho L (d c) (β c) (y' c)} {Nin : ∀ c b, ∀ x : (β c b).dom.S, Set (CoordAt (β c b).dom x)} (hD : ∀ c, (D c).IsExact (Nin c)) (hp : ∀ c, (y' c).IsPlain) (g : ∀ c, Building.Iso (y' c) (y c))
    (hκ : ∀ c, ∀ e ∈ freeEnds (β c), e ∉ (D c).𝔓.A → ∃ κ : ℂ, 1 ≤ ‖κ‖ ∧ ‖κ‖ ≤ Real.exp (2 * Real.pi * (L' - L)) ∧ ∀ᶠ x in 𝓝 e.2, D'.φ ⟨c, (g c).φ.φ ((D c).Θ e)⟩ ((g c).φ.φ ((D c).Θ ⟨e.1, x⟩)) = κ * (D c).φ e x)
    {Λ' : C → FormSpace δ → ℚ≥0} {Λ : ∀ c, K c → FormSpace δ → ℚ≥0} (hΛ : ∀ c (ec : (y' c).Forms), (D c).IsCollarValue (Λ c) ec (Λ' c (formClass (y' c) ec))) :
    ∃ D'' : Decomposition stdRho L (fun i : Σ c, K c => d i.1 i.2) (fun i => β i.1 i.2) α, D''.IsExact (fun i => Nin i.1 i.2) ∧
      (∀ c b x, (⟨b, x⟩ : Σ b, (β c b).dom.S) ∈ (D c).shallow (L + 4) → D''.Θ ⟨⟨c, b⟩, x⟩ = D'.Θ ⟨c, (g c).φ.φ ((D c).Θ ⟨b, x⟩)⟩) ∧
      (∀ c b x, D''.φ ⟨⟨c, b⟩, x⟩ = (D c).φ ⟨b, x⟩) ∧
      (∀ c b, ∀ ζ ∈ (β c b).data.neg ∪ (β c b).data.pos, (⟨⟨c, b⟩, ζ⟩ : Σ i : Σ c, K c, (β i.1 i.2).dom.S) ∈ D''.𝔓.A ↔ (⟨b, ζ⟩ : Σ b, (β c b).dom.S) ∈ (D c).𝔓.A ∨ (⟨c, (g c).φ.φ ((D c).Θ ⟨b, ζ⟩)⟩ : Σ c, (y c).dom.S) ∈ D'.𝔓.A) ∧
      (∀ c b, ∀ ζ ∈ (β c b).data.neg ∪ (β c b).data.pos, (⟨⟨c, b⟩, ζ⟩ : Σ i : Σ c, K c, (β i.1 i.2).dom.S) ∉ D''.𝔓.A → ∀ x, (⟨b, x⟩ : Σ b, (β c b).dom.S) ∈ (endDiscs (D c).φ).D ⟨b, ζ⟩ → D''.Θ ⟨⟨c, b⟩, x⟩ = D'.Θ ⟨c, (g c).φ.φ ((D c).Θ ⟨b, x⟩)⟩) ∧
      (∀ V : C → Set (Building H 3 (δ.δ 0).δ), (∀ c, Natural (V c) (d' c)) → (∀ c, y' c ∈ V c) → (∀ c, (D c).CarriesDiscs (d' c)) → ∀ d₀ : DiscFam δ, D''.CarriesDiscs d₀ ↔ D'.CarriesDiscs d₀) ∧
      ∀ e v, D'.IsCollarValue Λ' e v → D''.IsCollarValue (fun i : Σ c, K c => Λ i.1 i.2) e v := by
  let inn : ∀ c, Decomposition stdRho L (d c) (β c) (y c) := fun c => (D c).mapIso (hD c) hL isStraightening_stdRho (hp c) (g c)
  have hinn : ∀ c, (inn c).IsExact (Nin c) := fun c => mapIso_isExact (hD c) hL isStraightening_stdRho (hp c) (g c)
  have hpy : ∀ c, (y c).IsPlain := fun c => (hp c).iso (g c)
  have hexp : (1 : ℝ) ≤ Real.exp (2 * Real.pi * (L' - L)) := Real.one_le_exp (mul_nonneg (by positivity) (by linarith))
  -- the constants
  have hex : ∀ e : Σ c, (y c).dom.S, ∃ κ : ℂ, 1 ≤ ‖κ‖ ∧ ‖κ‖ ≤ Real.exp (2 * Real.pi * (L' - L)) ∧ ∀ e₁ ∈ freeEnds (β e.1), e₁ ∉ (D e.1).𝔓.A → (g e.1).φ.φ ((D e.1).Θ e₁) = e.2 →
      ∀ᶠ x in 𝓝 e₁.2, D'.φ ⟨e.1, (g e.1).φ.φ ((D e.1).Θ e₁)⟩ ((g e.1).φ.φ ((D e.1).Θ ⟨e₁.1, x⟩)) = κ * (D e.1).φ e₁ x := by
    rintro ⟨c, x⟩
    by_cases h : ∃ e₁ ∈ freeEnds (β c), e₁ ∉ (D c).𝔓.A ∧ (g c).φ.φ ((D c).Θ e₁) = x
    · obtain ⟨e₁, h1, h2, h3⟩ := h
      obtain ⟨κ, k1, k2, k3⟩ := hκ c e₁ h1 h2
      refine ⟨κ, k1, k2, fun e₂ h4 h5 h6 => ?_⟩
      obtain rfl := (D c).Θ_injective_ends h1 h4 h2 h5 ((g c).φ.φ.injective (h3.trans h6.symm))
      exact k3
    · exact ⟨1, by rw [norm_one], by rw [norm_one]; exact hexp, fun e₁ h1 h2 h3 => absurd ⟨e₁, h1, h2, h3⟩ h⟩
  choose κ k1 k2 k3 using hex
  -- a common radius
  obtain ⟨r, r1, r2, r3⟩ : ∃ r : ℝ, r < 1 ∧ D'.r ≤ r ∧ ∀ c, (inn c).r ≤ r := by
    have h1 : (range fun o : Option C => o.elim D'.r fun b => (inn b).r).Finite := finite_range _
    have h2 : (range fun o : Option C => o.elim D'.r fun b => (inn b).r).Nonempty := range_nonempty _
    obtain ⟨o, ho⟩ := h2.csSup_mem h1
    refine ⟨_, ?_, le_csSup h1.bddAbove ⟨none, rfl⟩, fun b => le_csSup h1.bddAbove ⟨some b, rfl⟩⟩
    rw [← ho]
    cases o with
    | none => exact D'.r_lt
    | some b => exact (inn b).r_lt
  let P : NestedPair stdRho L L' d' d β y α :=
    { out := D'
      inn := inn
      Nout := Nout
      Ninn := Nin
      out_exact := hD'
      inn_exact := hinn
      hρ := isStraightening_stdRho
      hL := hL
      hLL := hLL
      not_cyl := fun c => (hpy c).not_cyl
      not_iface := fun c => (hpy c).not_iface
      r := r
      r_lt := r1
      out_le := r2
      inn_le := r3
      κ := κ
      one_le := fun e _ => k1 e
      κ_le := fun e _ => k2 e
      germ := fun c e he hA => k3 ⟨c, (g c).φ.φ ((D c).Θ e)⟩ e he hA rfl }
  refine ⟨P.comp, P.comp_isExact, fun c b x hx => NestedPair.comp_Θ (P := P) (c := c) (b := b) (x := x) hx, fun _ _ _ => rfl, fun c b ζ hζ => NestedPair.mem_pairs_iff (P := P) hζ, fun c b ζ hζ hA x hx => ?_,
    fun V hV hy h d₀ => NestedPair.comp_carriesDiscs (P := P) fun c => mapIso_carriesDiscs (hD c) hL isStraightening_stdRho (hp c) (g c) (hV c) (hy c) (h c), fun e v hv => ?_⟩
  · have h1 := fun h => hA ((NestedPair.mem_pairs_iff (P := P) hζ).2 h)
    have hF : (⟨⟨c, b⟩, ζ⟩ : NestedPair.Pt β) ∈ P.F := ⟨hζ, fun h => h1 (Or.inl h)⟩
    exact NestedPair.Θ_disc (P := P) (p := ⟨⟨c, b⟩, x⟩) hF (by rw [NestedPair.π_F hF]; exact fun h => h1 (Or.inr h)) (P.mem_disc_iff.2 hx)
  refine NestedPair.isCollarValue_comp (P := P) (Λ' := Λ') (Λ := Λ) (fun c ec => ?_) hv
  have h1 := mapIso_isCollarValue (hD c) hL isStraightening_stdRho (hp c) (g c) (hΛ c ((g c).symm.actCLE ec))
  have h2 : (g c).actCLE ((g c).symm.actCLE ec) = ec := by
    rw [← Building.Iso.actCLE_trans, show (g c).symm.trans (g c) = Building.Iso.refl _ from Building.Iso.ext (by ext x; exact (g c).φ.φ_symm_apply x), Building.Iso.actCLE_refl]
  rw [h2, formClass_iso] at h1
  exact h1

end Decomposition

end SFT
