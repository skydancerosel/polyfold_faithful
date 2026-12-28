import SFT.Compactness.OffPoints
import SFT.Compactness.DomainWindows

/-!
# The limit of a sequence of buildings off the special points

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.2.  A sequence of stable connected holomorphic buildings of one genus, with one number of marked points and bounded energy, has a subsequence whose domains are glued surfaces of one
noded surface, such that the maps converge off its special points after shifts on the components.  The statements and the proofs are ours.

* **`DomainSequence.exists_limitOff`**: the maps, for a sequence of domains with the bound for the gradient.
* **`exists_limitOff`**: the domains and the maps together; the constants do not depend on the sequence.
* `LimitOff.limitData`, **`exists_limitData_of_windows`**: the limit data `LimitData`, if the windows on the cylinders without special points have small area.
* **`exists_limitData`**: the domains, the maps and the limit data together, for each sequence of one signature and bounded energy; `exists_limitOff_noNeckLoss`: the same without the constants.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {Φ : Q → RN N}

/-- **The limit off the special points** of a sequence of buildings whose domains are glued surfaces of one surface, for a further subsequence. -/
theorem DomainSequence.exists_limitOff {F : ℕ → OrderedBuilding H J} (S : DomainSequence F) (hΦ : IsProperEmbedding E Φ) {c : DecayConstants H} (hc : ∀ i, PointsDecay Φ c (F (S.κ i)).B {x | x ∈ S.T i}) :
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (σ : ℕ → (S.sub hψ).D.X.S → ℝ) (a₀ : (S.sub hψ).D.X.S → ℝ) (u₀ : (S.sub hψ).D.X.S → Q) (fl : (S.sub hψ).D.X.S → ℕ),
      LimitOff (fun i => F ((S.sub hψ).κ i)) (S.sub hψ).added (S.sub hψ).D σ a₀ u₀ fl (S.sub hψ).orb := by
  -- the floors
  obtain ⟨ψ₁, hψ₁, fl, hfl, hfl'⟩ := S.D.exists_floor (F := fun i => (F (S.κ i)).B.floor) (fun i => (F (S.κ i)).curve.floor_const) (N := S.top) fun i y => ((F (S.κ i)).curve.floor_le y).trans_eq (S.top_eq i)
  -- the maps
  let S₁ := S.sub hψ₁
  have h1 : ∀ i, ∀ y ∉ ((F (S₁.κ i)).toNodal (S₁.added i)).special, CylHol J.Jtilde ((F (S₁.κ i)).toNodal (S₁.added i)).j (F (S₁.κ i)).B.a (F (S₁.κ i)).B.u y := fun i y hy =>
    (F (S₁.κ i)).curve.cylHol fun h => hy (((F (S₁.κ i)).mem_special_toNodal (S₁.added i)).2 (Or.inl (BuildingData.punct_subset_special h)))
  have h2 : ∀ i, GradLE Φ ((F (S₁.κ i)).toNodal (S₁.added i)) (F (S₁.κ i)).B.a (F (S₁.κ i)).B.u c.B := fun i φ hφ ht hs => (hc (ψ₁ i)).norm_fderiv_le (S₁.added i) φ hφ ht hs
  obtain ⟨ψ₂, hψ₂, σ, a₀, u₀, hσ, hlim⟩ := S₁.D.exists_limit_off hΦ h1 h2
  exact ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, σ, a₀, u₀, fl,
    { shift := hσ
      conv_a := fun p hp => (hlim p hp).1
      conv_u := fun p hp => (hlim p hp).2.1
      hol := fun p hp => (hlim p hp).2.2
      floor_const := hfl
      floor := fun p hp => (hψ₂.tendsto_atTop.prodMap tendsto_id).eventually (hfl' p hp)
      par := (S.sub (hψ₁.comp hψ₂)).par
      orbit := (S.sub (hψ₁.comp hψ₂)).orbit }⟩

/-- **The limit off the special points**, [BEHWZ], 10.2.2.  There are constants `c`, which depend on `J`, `g`, `μ` and `Λ` only, such that each sequence of stable connected holomorphic buildings of genus `g` with `μ` marked points and energy at most `Λ` has a subsequence with added points `T i`, for which the domains are glued surfaces of one
surface, the maps converge off the special points after shifts, and the bounds `PointsDecay` hold: the gradient is bounded on the discs which avoid the special points, and on the cylinders which avoid them the maps are near trivial cylinders or points. -/
theorem exists_limitOff (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (g : ℤ) (μ : ℕ) (Λ : ℝ) :
    ∃ c : DecayConstants H, c.μ₀ = μ₀ ∧ c.IsGood δ ∧ ∀ F : ℕ → OrderedBuilding H J, (∀ i, (F i).HasSignature g μ ∧ (F i).B.EnergyLE Λ) →
      ∃ (S : DomainSequence F) (σ : ℕ → S.D.X.S → ℝ) (a₀ : S.D.X.S → ℝ) (u₀ : S.D.X.S → Q) (fl : S.D.X.S → ℕ), (∀ i, PointsDecay Φ c (F (S.κ i)).B {x | x ∈ S.T i}) ∧
        LimitOff (fun i => F (S.κ i)) S.added S.D σ a₀ u₀ fl S.orb := by
  obtain ⟨c, h3, h4, key⟩ := exists_domainSequence J hn hN hΦ δ h0 h2 g μ Λ
  refine ⟨c, h3, h4, fun F hF => ?_⟩
  obtain ⟨S, hS⟩ := key F hF
  obtain ⟨ψ, hψ, σ, a₀, u₀, fl, h⟩ := S.exists_limitOff hΦ hS
  exact ⟨S.sub hψ, σ, a₀, u₀, fl, fun i => hS (ψ i), h⟩

/-- **The limit data**, if no area is lost in the necks. -/
theorem LimitOff.limitData {F : ℕ → OrderedBuilding H J} {T : ∀ i, List (F i).X.S} {M : ℕ} {hT : ∀ i, (F i).IsAdded (T i) M} {D : GluedSeq fun i => (F i).toNodal (hT i)} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {fl : D.X.S → ℕ} {orb : Fin M → OrbitsStar H}
    (h : LimitOff F hT D σ a₀ u₀ fl orb) (hν : NoNeckLoss D fun i => (F i).areaOn (hT i)) : LimitData (E := E) D (fun i => (F i).B.a) (fun i => (F i).B.u) (fun i => (F i).areaOn (hT i)) σ a₀ u₀ where
  shift := h.shift
  conv_a p h1 h2 := h.conv_a p fun h3 => h3.elim h2 h1
  conv_u p h1 h2 := h.conv_u p fun h3 => h3.elim h2 h1
  necks := hν

/-- **The limit data from the bounds off the special points.**  For each bound `C₁` of the gradient there are `ħ` and `W` such that the limit off the special points gives limit data, if off the special points the gradient is at most `C₁` and the windows of length `2W` have area less than `ħ`. -/
theorem exists_limitData_of_windows (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (C₁ : ℝ) :
    ∃ ħ W : ℝ, 0 < ħ ∧ 0 < W ∧ ∀ (F : ℕ → OrderedBuilding H J) (T : ∀ i, List (F i).X.S) (M : ℕ) (hT : ∀ i, (F i).IsAdded (T i) M) (D : GluedSeq fun i => (F i).toNodal (hT i)) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (fl : D.X.S → ℕ) (orb : Fin M → OrbitsStar H),
      LimitOff F hT D σ a₀ u₀ fl orb → (∀ i, let _ : MeasurableSpace (F i).X.S := borel _; have _ : BorelSpace (F i).X.S := ⟨rfl⟩; SmallWindows (F i).B Φ ((F i).toNodal (hT i)).special C₁ W ħ) →
        LimitData (E := E) D (fun i => (F i).B.a) (fun i => (F i).B.u) (fun i => (F i).areaOn (hT i)) σ a₀ u₀ := by
  obtain ⟨ħ, W, h1, h2, key⟩ := exists_noNeckLoss_of_windows J hn hN hΦ C₁
  refine ⟨ħ, W, h1, h2, fun F T M hT D σ a₀ u₀ fl orb h hw => h.limitData ?_⟩
  exact key D (fun i => (F i).B) (fun i => (F i).curve) (fun i x hx => ((F i).mem_special_toNodal (hT i)).2 (Or.inl (BuildingData.punct_subset_special hx))) hw

/-- **The limit data of a sequence of buildings of bounded energy**, [BEHWZ], 10.2.1–10.2.3.  Let `2 ≤ n` and let `H` be nondegenerate.  There are a bound `C₁` for the gradient, numbers `ħ`, `W > 0` and constants `c`, which depend on `J`, `Φ`, `g`, `μ` and `Λ` only, such that each sequence of stable connected holomorphic buildings of genus `g` with `μ` marked
points and energy at most `Λ` has a subsequence with added points, whose domains are glued surfaces of one noded surface, such that the maps converge off the special points after shifts and no area is lost in the necks and at the marked points.  The bounds `PointsDecay` and `SmallWindows` for the members hold too. -/
theorem exists_limitData (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (g : ℤ) (μ : ℕ) (Λ : ℝ) :
    ∃ (C₁ ħ W : ℝ) (c : DecayConstants H), 0 < ħ ∧ 0 < W ∧ c.μ₀ = μ₀ ∧ c.IsGood δ ∧ ∀ F : ℕ → OrderedBuilding H J, (∀ i, (F i).HasSignature g μ ∧ (F i).B.EnergyLE Λ) →
      ∃ (S : DomainSequence F) (σ : ℕ → S.D.X.S → ℝ) (a₀ : S.D.X.S → ℝ) (u₀ : S.D.X.S → Q) (fl : S.D.X.S → ℕ), (∀ i, PointsDecay Φ c (F (S.κ i)).B {x | x ∈ S.T i}) ∧
        (∀ i, let _ : MeasurableSpace (F (S.κ i)).X.S := borel _; have _ : BorelSpace (F (S.κ i)).X.S := ⟨rfl⟩; SmallWindows (F (S.κ i)).B Φ ((F (S.κ i)).toNodal (S.added i)).special C₁ W ħ) ∧
        LimitOff (fun i => F (S.κ i)) S.added S.D σ a₀ u₀ fl S.orb ∧
        LimitData (E := E) S.D (fun i => (F (S.κ i)).B.a) (fun i => (F (S.κ i)).B.u) (fun i => (F (S.κ i)).areaOn (S.added i)) σ a₀ u₀ := by
  obtain ⟨C₁, hC₁⟩ := exists_domainSequence_windows J hn hN hΦ δ h0 h2 g μ Λ
  obtain ⟨ħ, W, h3, h4, key⟩ := exists_limitData_of_windows J hn hN hΦ C₁
  obtain ⟨c, h5, h6, hc⟩ := hC₁ ħ W h3
  refine ⟨C₁, ħ, W, c, h3, h4, h5, h6, fun F hF => ?_⟩
  obtain ⟨S, hS, hw⟩ := hc F hF
  obtain ⟨ψ, hψ, σ, a₀, u₀, fl, h⟩ := S.exists_limitOff hΦ hS
  exact ⟨S.sub hψ, σ, a₀, u₀, fl, fun i => hS (ψ i), fun i => hw (ψ i), h, key _ _ _ _ _ _ _ _ _ _ h fun i => hw (ψ i)⟩

/-- **The subsequence, the domains and the limit** in one statement, without the constants: the numbers of the negative and of the positive punctures are constant, the maps converge off the special points after shifts, and no area is lost in the necks. -/
theorem exists_limitOff_noNeckLoss (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (g : ℤ) (μ : ℕ) (Λ : ℝ) (F : ℕ → OrderedBuilding H J) (hF : ∀ i, (F i).HasSignature g μ ∧ (F i).B.EnergyLE Λ) :
    ∃ κ, StrictMono κ ∧ ∃ (M p q : ℕ) (T : ∀ i, List (F (κ i)).X.S) (hT : ∀ i, (F (κ i)).IsAdded (T i) M) (D : GluedSeq fun i => (F (κ i)).toNodal (hT i)) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (fl : D.X.S → ℕ) (orb : Fin M → OrbitsStar H),
      LimitOff (fun i => F (κ i)) hT D σ a₀ u₀ fl orb ∧ (∀ i, (F (κ i)).negs.length = p ∧ (F (κ i)).poss.length = q) ∧ NoNeckLoss D fun i => (F (κ i)).areaOn (hT i) := by
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  obtain ⟨δ⟩ := exists_weightSequence J hN
  obtain ⟨_, _, _, _, -, -, -, -, key⟩ := exists_limitData J hn hN (IsProperEmbedding.of_compactSpace he he'.injective he'') (δ.δ 0) one_pos (by linarith [Real.pi_gt_three]) g μ Λ
  obtain ⟨S, σ, a₀, u₀, fl, -, -, h1, h2⟩ := key F hF
  exact ⟨S.κ, S.strictMono, S.M, S.numNegs, S.numPoss, S.T, S.added, S.D, σ, a₀, u₀, fl, S.orb, h1, fun i => ⟨S.negs_eq i, S.poss_eq i⟩, h2.necks⟩

end SFT.Compactness
