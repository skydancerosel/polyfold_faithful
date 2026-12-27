import SFT.Building.FilledNecksProj

/-!
# The variables on the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4, §4.5.

In the patching the unknown on a neck is the element `ρ x` of the pair space, `ρ` the reading of the sections `x` which vanish at all ends in the trivialization of the neck.  The filled section is formed with the reading `h_j(ξ)` of a section `ξ`
of `ũ₀^* T(ℝ × Q)` in the chart.  Here the second is expressed by the first: if `ξ' = ξ + x`, with the same parameters, then `h_j(ξ') = h_j(ξ) + ρ x` near the ends.

* **`rd_add_iface`**, **`rd_add_node`**: this formula at an interface pair and at a node.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)
  {hm : (mapBundle 𝒜 h.free).IsMatched}

/-- Sums of functions which represent elements of the pair space. -/
lemma isRep_add {ι : Type} [Fintype ι] {ℓ m : ℕ} {d : ℕ → ℝ} {h0 : 0 ≤ d 0} {hmono : StrictMono d} {hk : 2 ≤ ℓ + m} {x x' : (pairSc ℓ d h0 hmono (Option ι)) m} {f f' : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}
    (hf : IsRep hk x f) (hf' : IsRep hk x' f') : IsRep hk (x + x') fun b y => f b y + f' b y := by
  simpa only [one_smul] using hf.lin hf' 1

/-- The function of `ρ x` near the ends is `Λ_y x(y)`. -/
theorem rho_values {j : Pr X.B} {𝒯 : NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))} (hM : Matched C j 𝒯)
    (M : NeckMaps hm 𝒯 (ℓ := 2) le_rfl (wtP_pos X j).le (wtP_mono X j)) :
    ∃ S₀ : ℝ, ∀ (x : (sec hm 3 (Nat.le_succ 2)) 0) (hk : 2 ≤ 3 + 0) g, IsRep hk (M.ρ 0 x) g → ∀ b (y : ℝ × ℝ), S₀ < y.1 →
      g b y = linAtP C j (polP X j (!b) y) (sev hm (Nat.le_succ 2) 0 (polP X j (!b) y) x) := by
  obtain ⟨S₁, h1⟩ := hM
  refine ⟨max S₁ (𝒯.s₀ + 2), fun x hk g hg b y hy => ?_⟩
  have hy1 : S₁ < y.1 := (le_max_left _ _).trans_lt hy
  have hy2 : 𝒯.s₀ + 2 < y.1 := (le_max_right _ _).trans_lt hy
  have hy0 : 0 < y.1 := by linarith [𝒯.one_le]
  obtain ⟨f, hf, h2⟩ := M.ρ_spec 0 hk x
  rw [hg.eq_on hf b hy0, h2 b y hy0, 𝒯.κ_one hy2.le, one_smul]
  obtain ⟨r, v, hw⟩ := 𝒜.exists_tv_of (q := X.B.u (polP X j (!b) y)) (sev_proj hm x (polP X j (!b) y))
  refine (congrArg _ hw).trans ((h1 b y hy1 r v).trans ?_)
  exact congrArg (linAtP C j (polP X j (!b) y)) hw.symm

/-- **The reading at an interface pair** of a section to which a section `x` is added which vanishes at all ends. -/
theorem rd_add_iface (z : IfacePair X.B) {𝒯 : NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X (.inl z)) (Fin (finrank ℝ E))} (hM : Matched C (.inl z) 𝒯)
    (M : NeckMaps hm 𝒯 (ℓ := 2) le_rfl (wtP_pos X (.inl z)).le (wtP_mono X (.inl z))) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∀ (ξ ξ' : (SecSp 𝒜 h) 0) (x : (sec hm 3 (Nat.le_succ 2)) 0),
      (∀ b (p : ℝ × ℝ), S ≤ p.1 → SecSp.val ξ' (polP X (.inl z) b p) = SecSp.val ξ (polP X (.inl z) b p) + sev hm (Nat.le_succ 2) 0 (polP X (.inl z) b p) x) →
      NearAt S (unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ').2)
        (unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ).2 + M.ρ 0 x) := by
  obtain ⟨S₀, h1⟩ := rho_values C hM M
  refine ⟨max S₀ C.T.s₁, fun S hS ξ ξ' x hv => ?_⟩
  have hk : 2 ≤ 3 + 0 := by omega
  obtain ⟨g, hg⟩ := exists_isRep_one hk (unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ).2)
  obtain ⟨g', hg'⟩ := exists_isRep_one hk (unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ').2)
  obtain ⟨f, hf⟩ := exists_isRep_one hk (M.ρ 0 x)
  have hS1 : C.T.s₁ ≤ S := (le_max_right _ _).trans hS
  have hS0 : 0 < S := zero_lt_one.trans_le (C.T.one_le.trans hS1)
  refine nearAt_of_rep hS0.le hg' (isRep_add hg hf) fun b y hy => ?_
  have a1 := isRep_unswap _ hg (!b) (hS0.trans hy)
  have a2 := isRep_unswap _ hg' (!b) (hS0.trans hy)
  rw [Bool.not_not] at a1 a2
  change g' b y = g b y + f b y
  rw [h1 x hk f hf b y (((le_max_left _ _).trans hS).trans_lt hy)]
  refine a2.trans (Eq.trans ?_ (congrArg (· + _) a1.symm))
  refine eq_add_of_sub_eq' ((halfVal_sub_iface C z (!b) ξ' ξ (hS1.trans hy.le)).trans ?_)
  rw [hv _ y hy.le, add_sub_cancel_left]

/-- **The reading at a node** of a section to which a section `x` is added which vanishes at all ends; the value at the node does not change. -/
theorem rd_add_node (e : FloorNode X.B) {𝒯 : NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X (.inr e)) (Fin (finrank ℝ E))} (hM : Matched C (.inr e) 𝒯)
    (M : NeckMaps hm 𝒯 (ℓ := 2) le_rfl (wtP_pos X (.inr e)).le (wtP_mono X (.inr e))) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∀ (ξ ξ' : (SecSp 𝒜 h) 0) (x : (sec hm 3 (Nat.le_succ 2)) 0), SecSp.val ξ' (nodeL e) = SecSp.val ξ (nodeL e) →
      (∀ b (p : ℝ × ℝ), S ≤ p.1 → SecSp.val ξ' (polP X (.inr e) b p) = SecSp.val ξ (polP X (.inr e) b p) + sev hm (Nat.le_succ 2) 0 (polP X (.inr e) b p) x) →
      (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ').1 = (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).1 ∧
      NearAt S (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ').2)
        (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).2 + M.ρ 0 x) := by
  obtain ⟨S₀, h1⟩ := rho_values C hM M
  refine ⟨max S₀ C.T.s₁, fun S hS ξ ξ' x h0 hv => ⟨by rw [rd_node_fst, rd_node_fst, h0], ?_⟩⟩
  have hk : 2 ≤ 3 + 0 := by omega
  obtain ⟨g, hg⟩ := exists_isRep_one hk (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).2)
  obtain ⟨g', hg'⟩ := exists_isRep_one hk (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ').2)
  obtain ⟨f, hf⟩ := exists_isRep_one hk (M.ρ 0 x)
  have hS1 : C.T.s₁ ≤ S := (le_max_right _ _).trans hS
  have hS0 : 0 < S := zero_lt_one.trans_le (C.T.one_le.trans hS1)
  refine nearAt_of_rep hS0.le hg' (isRep_add hg hf) fun b y hy => ?_
  have a1 := isRep_unswap _ hg (!b) (hS0.trans hy)
  have a2 := isRep_unswap _ hg' (!b) (hS0.trans hy)
  rw [Bool.not_not] at a1 a2
  change g' b y = g b y + f b y
  rw [h1 x hk f hf b y (((le_max_left _ _).trans hS).trans_lt hy)]
  refine a2.trans (Eq.trans ?_ (congrArg (· + _) a1.symm))
  refine eq_add_of_sub_eq' ((halfVal_sub_node C e (!b) h0 (hS1.trans hy.le)).trans ?_)
  rw [hv _ y hy.le, add_sub_cancel_left]

end SFT.Filler
