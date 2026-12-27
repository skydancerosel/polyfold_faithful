import SFT.Perturbation.CollarExistsNest
import SFT.Perturbation.InductionInnerRatio

/-!
# The composition of the decompositions of the pieces with a decomposition

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, D1.7.

* **`Decomposition.exists_composed`**: a decomposition of `α` into pieces `y_c` at the depth `L'`, and decompositions of buildings `y'_c ≅ y_c` at the depth `L`, `L + 2 ≤ L'`, give one of `α` at the depth `L` into all the small pieces, with the product of the maps, and the values of the collar formula compose.
* `Decomposition.exists_renamed_pieces`: other names for the pieces, for data which depend on the charts at the pieces.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

namespace Decomposition

/-- At different ends which are not paired `Θ` has different values. -/
theorem Θ_injective_ends {K : Type} [Finite K] {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L d β α) {e e' : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) (he' : e' ∈ freeEnds β) (hA : e ∉ D.𝔓.A) (hA' : e' ∉ D.𝔓.A)
    (h : D.Θ e = D.Θ e') : e = e' := by
  have hc : ∀ e ∈ freeEnds β, e ∈ (endDiscs D.φ).D e := fun e he => by
    obtain ⟨hφ, -⟩ := D.isDisc e he
    exact mem_endDiscs.2 ⟨hφ.1, by rw [hφ.2.1, norm_zero]; exact one_pos⟩
  rcases (D.gluing.eq_iff _ (D.disc_dom he hA (hc e he)) _ (D.disc_dom he' hA' (hc e' he'))).1 h with h | ⟨e₁, h1, -, ⟨h2, -⟩, -⟩
  · exact h
  · exact absurd (D.discs.disj e he e₁ (D.ends h1) e (hc e he) h2 ▸ h1) hA

/-- **The composition.** -/
theorem exists_composed {C : Type} [Fintype C] {K : C → Type} [∀ c, Fintype (K c)] {L L' : ℝ} (hL : 0 < L) (hLL : L + 2 ≤ L') {d' : C → DiscFam δ} {y y' : C → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {D' : Decomposition stdRho L' d' y α} {Nout : ∀ c, ∀ x : (y c).dom.S, Set (CoordAt (y c).dom x)} (hD' : D'.IsExact Nout)
    {d : ∀ c, K c → DiscFam δ} {β : ∀ c, K c → Building H 3 (δ.δ 0).δ} {D : ∀ c, Decomposition stdRho L (d c) (β c) (y' c)} {Nin : ∀ c b, ∀ x : (β c b).dom.S, Set (CoordAt (β c b).dom x)} (hD : ∀ c, (D c).IsExact (Nin c)) (hp : ∀ c, (y' c).IsPlain) (g : ∀ c, Building.Iso (y' c) (y c))
    (hκ : ∀ c, ∀ e ∈ freeEnds (β c), e ∉ (D c).𝔓.A → ∃ κ : ℂ, 1 ≤ ‖κ‖ ∧ ‖κ‖ ≤ Real.exp (2 * Real.pi * (L' - L)) ∧ ∀ᶠ x in 𝓝 e.2, D'.φ ⟨c, (g c).φ.φ ((D c).Θ e)⟩ ((g c).φ.φ ((D c).Θ ⟨e.1, x⟩)) = κ * (D c).φ e x)
    {Λ' : C → FormSpace δ → ℚ≥0} {Λ : ∀ c, K c → FormSpace δ → ℚ≥0} (hΛ : ∀ c (ec : (y' c).Forms), (D c).IsCollarValue (Λ c) ec (Λ' c (formClass (y' c) ec))) :
    ∃ D'' : Decomposition stdRho L (fun i : Σ c, K c => d i.1 i.2) (fun i => β i.1 i.2) α, D''.IsExact (fun i => Nin i.1 i.2) ∧
      (∀ c b x, (⟨b, x⟩ : Σ b, (β c b).dom.S) ∈ (D c).shallow (L + 4) → D''.Θ ⟨⟨c, b⟩, x⟩ = D'.Θ ⟨c, (g c).φ.φ ((D c).Θ ⟨b, x⟩)⟩) ∧ ∀ e v, D'.IsCollarValue Λ' e v → D''.IsCollarValue (fun i : Σ c, K c => Λ i.1 i.2) e v := by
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
  refine ⟨P.comp, P.comp_isExact, fun c b x hx => NestedPair.comp_Θ (P := P) (c := c) (b := b) (x := x) hx, fun e v hv => ?_⟩
  refine NestedPair.isCollarValue_comp (P := P) (Λ' := Λ') (Λ := Λ) (fun c ec => ?_) hv
  have h1 := mapIso_isCollarValue (hD c) hL isStraightening_stdRho (hp c) (g c) (hΛ c ((g c).symm.actCLE ec))
  have h2 : (g c).actCLE ((g c).symm.actCLE ec) = ec := by
    rw [← Building.Iso.actCLE_trans, show (g c).symm.trans (g c) = Building.Iso.refl _ from Building.Iso.ext (by ext x; exact (g c).φ.φ_symm_apply x), Building.Iso.actCLE_refl]
  rw [h2, formClass_iso] at h1
  exact h1

/-- **Other names for the pieces, with the ends**: the relations `R_b` may also depend on the parameter `q_b` and on whether the point is a paired end. The new decomposition carries the same fields of discs. -/
theorem exists_renamed_ends {K K' : Type} [Fintype K] [Fintype K'] (ε : K ≃ K') {Xb : K' → ChartData δ} {db : K' → DiscFam δ} {σ L : ℝ} {α : Building H 3 (δ.δ 0).δ} {q : ∀ k, (Xb (ε k)).Sp 0} {hq : ∀ k, q k ∈ (Xb (ε k)).O} {β : K → Building H 3 (δ.δ 0).δ}
    (Ψ : ∀ k, Building.Iso (β k) ((Xb (ε k)).glued (q k) (hq k))) {D : Decomposition stdRho L (fun k => db (ε k)) β α} (hD : D.IsExact fun k => pullDiscs (Ψ k) (normDiscs (Xb (ε k)) (db (ε k)) σ (q k) (hq k))) :
    ∃ (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : K' → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (D' : Decomposition stdRho L db β' α), D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb b) (db b) σ (q' b) (hq' b))) ∧
      (∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ k, q k ∈ U (ε k)) → ∀ b, q' b ∈ U b) ∧
      (∀ R : ∀ b, (Xb b).Sp 0 → (NodedSurface.sigma (Xb b).Y).S → α.dom.S → Prop → Prop, (∀ k z, R (ε k) (q k) z (D.Θ ⟨k, (Ψ k).φ.symm.φ ((Xb (ε k)).pr (q k) z)⟩) ((⟨k, (Ψ k).φ.symm.φ ((Xb (ε k)).pr (q k) z)⟩ : Σ k, (β k).dom.S) ∈ D.𝔓.A)) →
        ∀ b z, R b (q' b) z (D'.Θ ⟨b, (Ψ' b).φ.symm.φ ((Xb b).pr (q' b) z)⟩) ((⟨b, (Ψ' b).φ.symm.φ ((Xb b).pr (q' b) z)⟩ : Σ b, (β' b).dom.S) ∈ D'.𝔓.A)) ∧
      (∀ d₀ : DiscFam δ, D'.CarriesDiscs d₀ ↔ D.CarriesDiscs d₀) ∧
      ∀ (Λb : K' → FormSpace δ → ℚ≥0) e v, D.IsCollarValue (fun k => Λb (ε k)) e v → D'.IsCollarValue Λb e v := by
  have key : ∀ k b, ε k = b → ∃ (q' : (Xb b).Sp 0) (hq' : q' ∈ (Xb b).O) (Ψ' : Building.Iso (β k) ((Xb b).glued q' hq')), (∀ x, pullDiscs (Ψ k) (normDiscs (Xb (ε k)) (db (ε k)) σ (q k) (hq k)) x ⊆ pullDiscs Ψ' (normDiscs (Xb b) (db b) σ q' hq') x) ∧
      (∀ U : ∀ b, Set ((Xb b).Sp 0), q k ∈ U (ε k) → q' ∈ U b) ∧ ∀ R : ∀ b, (Xb b).Sp 0 → (NodedSurface.sigma (Xb b).Y).S → (β k).dom.S → Prop, (∀ z, R (ε k) (q k) z ((Ψ k).φ.symm.φ ((Xb (ε k)).pr (q k) z))) → ∀ z, R b q' z (Ψ'.φ.symm.φ ((Xb b).pr q' z)) := by
    rintro k _ rfl; exact ⟨q k, hq k, Ψ k, fun _ => Subset.rfl, fun _ h => h, fun _ h => h⟩
  choose q' hq' Ψ' k1 k2 k3 using fun b => key (ε.symm b) b (ε.apply_symm_apply b)
  have key2 : ∀ d' : K' → DiscFam δ, (fun b => db (ε (ε.symm b))) = d' → ∃ D' : Decomposition stdRho L d' (fun b => β (ε.symm b)) α, (∀ N, (D.reindex ε.symm).IsExact N → D'.IsExact N) ∧ (∀ b x, D'.Θ ⟨b, x⟩ = D.Θ ⟨ε.symm b, x⟩) ∧ (∀ b x, (⟨b, x⟩ : Σ b, (β (ε.symm b)).dom.S) ∈ D'.𝔓.A ↔ (⟨ε.symm b, x⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.A) ∧
      (∀ d₀ : DiscFam δ, D'.CarriesDiscs d₀ ↔ (D.reindex ε.symm).CarriesDiscs d₀) ∧ ∀ (Λ : K' → FormSpace δ → ℚ≥0) e v, (D.reindex ε.symm).IsCollarValue Λ e v → D'.IsCollarValue Λ e v := by
    rintro _ rfl; exact ⟨D.reindex ε.symm, fun _ h => h, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ _ h => h⟩
  obtain ⟨D', a1, a2, a4, a5, a3⟩ := key2 db (funext fun b => congrArg db (ε.apply_symm_apply b))
  refine ⟨q', hq', fun b => β (ε.symm b), Ψ', D', (a1 _ (reindex_isExact ε.symm hD)).mono fun b x _ => k1 b x, fun U hU b => k2 b U (hU _), fun R hR b z => ?_, fun d₀ => (a5 d₀).trans ⟨fun h k => ?_, fun h b => h (ε.symm b)⟩, fun Λb e v h => a3 _ _ _ ?_⟩
  · rw [a2, propext (a4 b _)]
    exact k3 b (fun b₁ r z x => R b₁ r z (D.Θ ⟨ε.symm b, x⟩) ((⟨ε.symm b, x⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.A)) (fun z => hR (ε.symm b) z) z
  · obtain ⟨b, rfl⟩ := ε.symm.surjective k
    exact h b
  · have h1 := (reindex_isCollarValue ε.symm (D := D) (Λ := fun k => Λb (ε k))).2 h
    rwa [show (fun b => Λb (ε (ε.symm b))) = Λb from funext fun b => congrArg Λb (ε.apply_symm_apply b)] at h1

/-- **Other names for the pieces**, for data which depend on the charts `X_b` at the pieces. The relations `R_b` and the sets `U_b` stand for the conditions of nearness. -/
theorem exists_renamed_pieces {K K' : Type} [Fintype K] [Fintype K'] (ε : K ≃ K') {Xb : K' → ChartData δ} {db : K' → DiscFam δ} {σ L : ℝ} {α : Building H 3 (δ.δ 0).δ} {q : ∀ k, (Xb (ε k)).Sp 0} {hq : ∀ k, q k ∈ (Xb (ε k)).O} {β : K → Building H 3 (δ.δ 0).δ}
    (Ψ : ∀ k, Building.Iso (β k) ((Xb (ε k)).glued (q k) (hq k))) {D : Decomposition stdRho L (fun k => db (ε k)) β α} (hD : D.IsExact fun k => pullDiscs (Ψ k) (normDiscs (Xb (ε k)) (db (ε k)) σ (q k) (hq k))) :
    ∃ (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : K' → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (D' : Decomposition stdRho L db β' α), D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb b) (db b) σ (q' b) (hq' b))) ∧
      (∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ k, q k ∈ U (ε k)) → ∀ b, q' b ∈ U b) ∧
      (∀ R : ∀ b, (NodedSurface.sigma (Xb b).Y).S → α.dom.S → Prop, (∀ k z, R (ε k) z (D.Θ ⟨k, (Ψ k).φ.symm.φ ((Xb (ε k)).pr (q k) z)⟩)) → ∀ b z, R b z (D'.Θ ⟨b, (Ψ' b).φ.symm.φ ((Xb b).pr (q' b) z)⟩)) ∧
      ∀ (Λb : K' → FormSpace δ → ℚ≥0) e v, D.IsCollarValue (fun k => Λb (ε k)) e v → D'.IsCollarValue Λb e v := by
  obtain ⟨q', hq', β', Ψ', D', h1, h2, h3, -, h4⟩ := exists_renamed_ends ε (Xb := Xb) (db := db) Ψ hD
  exact ⟨q', hq', β', Ψ', D', h1, h2, fun R hR => h3 (fun b _ z u _ => R b z u) hR, h4⟩

end Decomposition

end SFT
