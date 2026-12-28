import SFT.Compactness.DomainSequence
import SFT.Compactness.NeckLoss

/-!
# The domains of a sequence of buildings, with small windows

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.1 to 10.2.3.

The added points of `DomainSequence` can be chosen such that they have the property `SmallWindows` too: the gradient is at most `C₁` at the centres of the holomorphic discs which avoid the special points, and the windows of length `2W` of the holomorphic cylinders which avoid them have area less than `ħ`.  The bound `C₁` does
not depend on `ħ` and `W`, so these can be chosen after it.  The cylinders need no centre in the surface, so this applies to the necks of the glued surfaces.

* `exists_isAdded_of`, `exists_domainSequence_of`: the added points and the sequence of the domains for any property of sets of points which passes to larger sets and holds for a bounded number of points.
* `SmallWindows.mono`: more points may be added.  `exists_points_smallWindows`: the points of one building.
* **`exists_domainSequence_windows`**: the domains with the properties `PointsDecay` and `SmallWindows`.  `exists_domainSequence_noNeckLoss`: no area is lost in their necks.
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

/-! ## 1. Any property of the added points -/

/-- **The added points of one building**, for a property `G` of sets of points which passes to larger sets, and which holds for a bounded number of points which are not special.  This is `exists_isAdded` for any such property. -/
theorem exists_isAdded_of (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (g : ℤ) (μ : ℕ) (Λ : ℝ) {G : ∀ F : OrderedBuilding H J, Set F.X.S → Prop} (hm : ∀ F T T', G F T → T ⊆ T' → G F T')
    (hG : ∃ K₁ : ℕ, ∀ F : OrderedBuilding H J, F.HasSignature g μ → F.B.EnergyLE Λ → ∃ T₀ : Finset F.X.S, T₀.card ≤ K₁ ∧ (∀ x ∈ T₀, x ∉ F.B.special) ∧ G F T₀) :
    ∃ K : ℕ, ∀ F : OrderedBuilding H J, F.HasSignature g μ → F.B.EnergyLE Λ →
      F.B.top ≤ K ∧ Nat.card (ConnectedComponents F.X.S) ≤ K ∧ F.X.nodes.ncard ≤ K ∧ (∀ x ∈ F.B.punct, ∀ P : orbits H, F.B.orbit x = some P → P.1.T ≤ K) ∧
      ∃ (T : List F.X.S) (M : ℕ) (h : F.IsAdded T M), M ≤ K ∧ G F {x | x ∈ T} ∧ ∀ x : F.X.S, ¬ (F.toNodal h).IsUnstableComponent x := by
  classical
  obtain ⟨K₁, key⟩ := hG
  obtain ⟨K₂, hK₂⟩ := exists_components_bound_of_energy hn hN J g μ Λ
  refine ⟨μ + 5 * K₂ + K₁, fun F hF hΛ => ?_⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := hK₂ F hF hΛ
  refine ⟨by omega, by omega, by omega, fun x hx P hP => (k5 x hx P hP).trans (by exact_mod_cast (by omega : K₂ ≤ μ + 5 * K₂ + K₁)), ?_⟩
  have hloc : LocallyConnectedSpace F.X.S := ChartedSpace.locallyConnectedSpace E2 F.X.S
  let _ := Fintype.ofFinite (ConnectedComponents F.X.S)
  obtain ⟨T₀, hT₀, hTs, hd⟩ := key F hF hΛ
  -- three more points on each component
  have h3 : ∀ c : ConnectedComponents F.X.S, ∃ A : Finset F.X.S, (A : Set F.X.S) ⊆ connectedComponent (c.out : F.X.S) \ (F.B.special ∪ T₀) ∧ A.card = 3 := fun c => by
    have : NeBot (𝓝[≠] (c.out : F.X.S)) := neBot_nhdsNE_surface _
    have hinf : (connectedComponent (c.out : F.X.S) \ (F.B.special ∪ T₀)).Infinite := (infinite_of_mem_nhds (c.out : F.X.S) (isOpen_connectedComponent.mem_nhds mem_connectedComponent)).sdiff (F.curve.finite_special.union T₀.finite_toSet)
    exact hinf.exists_subset_card_eq 3
  choose A₃ hA₃ hA₃c using h3
  set T : Finset F.X.S := T₀ ∪ Finset.univ.biUnion A₃ with hT
  have hTcard : T.card ≤ K₁ + 3 * K₂ := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add hT₀ (Finset.card_biUnion_le.trans ?_))
    rw [Finset.sum_congr rfl fun c _ => hA₃c c, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
    omega
  have hmem : ∀ x ∈ T.toList, x ∉ F.B.special := fun x hx => by
    rcases Finset.mem_union.1 (Finset.mem_toList.1 hx) with h | h
    · exact hTs x h
    · obtain ⟨c, -, h⟩ := Finset.mem_biUnion.1 h
      exact fun h4 => (hA₃ c h).2 (Or.inl h4)
  have hadd : F.IsAdded T.toList (F.points T.toList).length := ⟨connected_quot hF.genus, T.nodup_toList, hmem, rfl⟩
  refine ⟨T.toList, _, hadd, ?_, ?_, fun x hx => ?_⟩
  · -- the number of the points
    have h4 : F.negs.length + F.poss.length ≤ F.B.punct.ncard := by
      have e1 : F.negs.length = F.B.neg.ncard := by
        rw [← List.toFinset_card_of_nodup F.nodup_negs, ← ncard_coe_finset]; congr 1; ext x; simp [F.mem_negs]
      have e2 : F.poss.length = F.B.pos.ncard := by
        rw [← List.toFinset_card_of_nodup F.nodup_poss, ← ncard_coe_finset]; congr 1; ext x; simp [F.mem_poss]
      rw [e1, e2, ← ncard_union_eq F.curve.neg_pos F.curve.finite_neg F.curve.finite_pos]
      exact ncard_le_ncard (union_subset (fun x hx => Or.inr (Or.inl hx)) fun x hx => Or.inl (Or.inl hx)) F.curve.finite_punct
    have h5 := hF.marked
    simp only [OrderedBuilding.points, List.length_append, Finset.length_toList]
    omega
  · exact hm F _ _ hd fun x hx => Finset.mem_toList.2 (Finset.mem_union_left _ hx)
  · -- each component is stable
    set c : ConnectedComponents F.X.S := ConnectedComponents.mk x with hcx
    have h8 : connectedComponent (c.out : F.X.S) = connectedComponent x := ConnectedComponents.coe_eq_coe.1 (mk_out _)
    have h9 : (A₃ c : Set F.X.S) ⊆ (F.toNodal hadd).special ∩ connectedComponent x := fun y hy =>
      ⟨(F.mem_special_toNodal hadd).2 (Or.inr (Finset.mem_toList.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hy⟩)))), h8 ▸ (hA₃ c hy).1⟩
    have h10 : 3 ≤ ((F.toNodal hadd).special ∩ connectedComponent x).ncard := by
      rw [← hA₃c c, ← ncard_coe_finset]
      exact ncard_le_ncard h9 ((finite_special _).subset inter_subset_left)
    rcases hx with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd (h10.trans h) (by norm_num)
    · have h11 : ((F.toNodal hadd).special ∩ connectedComponent x).ncard = 0 := by
        have := congrArg ncard h
        rwa [ncard_empty] at this
      omega

/-- **The domains of a sequence of buildings of bounded energy**, for a property `G` as in `exists_isAdded_of`.  This is `exists_domainSequence` for any such property. -/
theorem exists_domainSequence_of (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (g : ℤ) (μ : ℕ) (Λ : ℝ) {G : ∀ F : OrderedBuilding H J, Set F.X.S → Prop} (hm : ∀ F T T', G F T → T ⊆ T' → G F T')
    (hG : ∃ K₁ : ℕ, ∀ F : OrderedBuilding H J, F.HasSignature g μ → F.B.EnergyLE Λ → ∃ T₀ : Finset F.X.S, T₀.card ≤ K₁ ∧ (∀ x ∈ T₀, x ∉ F.B.special) ∧ G F T₀)
    (F : ℕ → OrderedBuilding H J) (hF : ∀ i, (F i).HasSignature g μ ∧ (F i).B.EnergyLE Λ) : ∃ S : DomainSequence F, ∀ i, G (F (S.κ i)) {x | x ∈ S.T i} := by
  classical
  obtain ⟨K, key⟩ := exists_isAdded_of J hn hN g μ Λ hm hG
  choose k1 k2 k3 k4 T M hT hM hTd hst using fun i => key (F i) (hF i).1 (hF i).2
  -- the numbers, the orbits and the floors take finitely many values
  let f : ℕ → (Fin 6 → ℕ) × List (OrbitsStar H × ℕ) := fun i => (![(F i).B.top, (F i).marks.length, (F i).negs.length, (F i).poss.length, (F i).X.nodes.ncard, Nat.card (ConnectedComponents (F i).X.S)], ((F i).points (T i)).map fun x => ((F i).B.orbit x, (F i).B.floor x))
  have hf : (range f).Finite := by
    set P : Set (OrbitsStar H × ℕ) := (insert none (some '' {P : orbits H | P.1.T ≤ K})) ×ˢ Iic K with hP
    have hPf : P.Finite := (((finite_orbits_le hN (K : ℝ)).image _).insert _).prod (finite_Iic K)
    have : Finite P := hPf.to_subtype
    have h3 : (List.map (Subtype.val : P → _) '' {l : List P | l.length ≤ K}).Finite := (List.finite_length_le P K).image _
    refine ((Set.Finite.pi' fun _ : Fin 6 => finite_Iic K).prod h3).subset ?_
    rintro _ ⟨i, rfl⟩
    have hlen : ((F i).points (T i)).length ≤ K := (hT i).length.trans_le (hM i)
    refine ⟨fun j => ?_, ?_⟩
    · have h4 : (F i).marks.length + (F i).negs.length + (F i).poss.length + (T i).length ≤ K := by simpa [OrderedBuilding.points, add_assoc] using hlen
      fin_cases j
      exacts [k1 i, show (F i).marks.length ≤ K by omega, show (F i).negs.length ≤ K by omega, show (F i).poss.length ≤ K by omega, k3 i, k2 i]
    · have h5 : ∀ y ∈ ((F i).points (T i)).map fun x => ((F i).B.orbit x, (F i).B.floor x), y ∈ P := fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
        refine ⟨?_, ((F i).curve.floor_le x).trans (k1 i)⟩
        change (F i).B.orbit x ∈ _
        cases h6 : (F i).B.orbit x with
        | none => exact Or.inl rfl
        | some P => exact Or.inr ⟨P, k4 i x (by_contra fun h7 => by rw [((F i).curve.orbit_none x).2 h7] at h6; cases h6) P h6, rfl⟩
      refine ⟨List.pmap Subtype.mk _ h5, ?_, ?_⟩
      · change List.length _ ≤ K
        rw [List.length_pmap, List.length_map]; exact hlen
      · rw [List.map_pmap]; exact (List.pmap_eq_map _).trans (List.map_id _)
  obtain ⟨b, κ₁, hκ₁, hb⟩ := exists_subseq_const f hf
  have hMb : ∀ i, M (κ₁ i) = b.2.length := fun i => by rw [← (hT (κ₁ i)).length, ← hb i, List.length_map]
  have hT' : ∀ i, (F (κ₁ i)).IsAdded (T (κ₁ i)) b.2.length := fun i => hMb i ▸ hT (κ₁ i)
  have hst' : ∀ i x, ¬ ((F (κ₁ i)).toNodal (hT' i)).IsUnstableComponent x := fun i => by
    have h3 : ∀ (M' : ℕ) (e : M (κ₁ i) = M') (h : (F (κ₁ i)).IsAdded (T (κ₁ i)) M') (x : (F (κ₁ i)).X.S), ¬ ((F (κ₁ i)).toNodal h).IsUnstableComponent x := by
      rintro _ rfl h; exact hst (κ₁ i)
    exact h3 _ (hMb i) (hT' i)
  -- one use of the compactness of the domains
  obtain ⟨κ₂, hκ₂, ⟨D⟩⟩ := domainCompactness b.2.length (K + g.natAbs) (fun i => (F (κ₁ i)).toNodal (hT' i)) (fun i => (k2 (κ₁ i)).trans (by omega)) (fun i => (k3 (κ₁ i)).trans (by omega)) fun i => by
    rw [OrderedBuilding.arithGenus_toNodal (hT' i) (hF (κ₁ i)).1.genus]; omega
  obtain ⟨κ₃, θ, hκ₃, hpar⟩ := D.exists_sub_par
  have hb1 : ∀ i j, (f (κ₁ i)).1 j = b.1 j := fun i j => by rw [hb]
  have hb2 : ∀ i (m : Fin b.2.length), ((F (κ₁ i)).B.orbit (((F (κ₁ i)).toNodal (hT' i)).marked m), (F (κ₁ i)).B.floor (((F (κ₁ i)).toNodal (hT' i)).marked m)) = b.2.get m := fun i m => by
    have h3 : (f (κ₁ i)).2 = b.2 := by rw [hb]
    have h4 : (f (κ₁ i)).2.get (m.cast (by rw [h3])) = b.2.get m := by
      simp only [List.get_eq_getElem, h3, Fin.val_cast]
    rw [← h4]
    simp only [f, List.get_eq_getElem, List.getElem_map]
    rfl
  refine ⟨⟨fun i => κ₁ (κ₂ (κ₃ i)), hκ₁.comp (hκ₂.comp hκ₃), b.2.length, fun i => T (κ₁ (κ₂ (κ₃ i))), fun i => hT' (κ₂ (κ₃ i)), D.comp hκ₃, b.1 0, b.1 1, b.1 2, b.1 3, b.1 4, b.1 5, fun m => (b.2.get m).1, fun m => (b.2.get m).2, θ,
    fun i => hb1 _ 0, fun i => hb1 _ 1, fun i => hb1 _ 2, fun i => hb1 _ 3, fun i => hb1 _ 4, fun i => hb1 _ 5, fun i m => congrArg Prod.fst (hb2 _ m), fun i m => congrArg Prod.snd (hb2 _ m), fun x => (hpar x).1, fun x => (hpar x).2, fun i => hst' _⟩, fun i => hTd _⟩

/-! ## 2. Small windows -/

/-- More points may be added. -/
theorem SmallWindows.mono {X : NodedSurface} [MeasurableSpace X.S] [BorelSpace X.S] {B : BuildingData H X} {Z Z' : Set X.S} {C₁ W ħ : ℝ} (h : SmallWindows B Φ Z C₁ W ħ) (hZ : Z ⊆ Z') : SmallWindows B Φ Z' C₁ W ħ where
  grad ψ hψ ht hav := h.grad ψ hψ ht fun z hz h1 => hav z hz (hZ h1)
  window φ hφ s hav := h.window φ hφ s fun p hp => ⟨(hav p hp).1, fun h1 => (hav p hp).2 (hZ h1)⟩

/-- **Small windows for a bounded number of points**: `C₁` depends on `J`, the embedding and `Λ` only, and the number of the points on `ħ` and `W` too. -/
theorem exists_points_smallWindows (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (Λ : ℝ) :
    ∃ C₁ : ℝ, ∀ ħ W : ℝ, 0 < ħ → ∃ K : ℕ, ∀ (X : NodedSurface) [MeasurableSpace X.S] [BorelSpace X.S] (B : BuildingData H X), B.IsCurveBuilding J → B.EnergyLE Λ → ∃ T : Finset X.S, T.card ≤ K ∧ (∀ x ∈ T, x ∉ B.special) ∧ SmallWindows B Φ (B.special ∪ T) C₁ W ħ := by
  obtain ⟨ħ₁, hħ₁, C₁, hC₁⟩ := exists_gradient_bound_building hn hN J hΦ Λ
  refine ⟨C₁, fun ħ W hħ => ?_⟩
  obtain ⟨K, hK⟩ := exists_points_meeting_large_cylinders hħ₁ hħ W Λ
  refine ⟨K, fun X _ _ B hB hΛ => ?_⟩
  obtain ⟨T, hT, hTs, hd, hc⟩ := hK X B.areaMeasure (hB.areaMeasure_univ_le hn hN hΛ) B.special
  refine ⟨T, hT, hTs, fun φ hφ ht hav => ?_, fun φ hφ s hav => ?_⟩
  · have h3 : ball (0 : ℂ) (1 / 2) ⊆ φ.target := (ball_subset_ball (by norm_num)).trans ht
    refine hC₁ X B hB hΛ φ hφ ht (fun z hz hp => hav z hz (Or.inl (BuildingData.punct_subset_special hp))) ?_
    rw [← hB.areaMeasure_image hφ measurableSet_ball h3]
    exact hd φ hφ ht fun z hz => ⟨fun h => hav z hz (Or.inl h), fun h => hav z hz (Or.inr h)⟩
  · refine (measure_mono (image_mono fun p hp => ?_)).trans_lt (hc φ hφ s fun p hp => ⟨(hav p hp).1, fun h => (hav p hp).2 (Or.inl h), fun h => (hav p hp).2 (Or.inr h)⟩)
    have h1 : s - W < p.1 := hp.1.1
    have h2 : p.1 < s + W := hp.1.2
    change |p.1 - s| ≤ W
    rw [abs_le]; constructor <;> linarith

instance {F : OrderedBuilding H J} {T : List F.X.S} {M : ℕ} (h : F.IsAdded T M) : MeasurableSpace (NodedSurface.ofNodal (F.toNodal h)).S := inferInstanceAs (MeasurableSpace (F.toNodal h).S)
instance {F : OrderedBuilding H J} {T : List F.X.S} {M : ℕ} (h : F.IsAdded T M) : BorelSpace (NodedSurface.ofNodal (F.toNodal h)).S := inferInstanceAs (BorelSpace (F.toNodal h).S)

/-- **The domains of a sequence of buildings of bounded energy, with small windows**, [BEHWZ], 10.2.1 to 10.2.3.  There is a bound `C₁` for the gradient, which depends on `J`, the embedding and `Λ` only, such that for all `ħ > 0` and `W` there are constants `c` with the following property.  Each sequence of stable connected holomorphic buildings of
genus `g` with `μ` marked points and energy at most `Λ` has a subsequence with added points for which the domains converge, `DomainSequence`, such that the added points have the bounds `PointsDecay` for `c`, and the special points of the surfaces have the property `SmallWindows` for `C₁`, `W`, `ħ`. -/
theorem exists_domainSequence_windows (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (g : ℤ) (μ : ℕ) (Λ : ℝ) :
    ∃ C₁ : ℝ, ∀ ħ W : ℝ, 0 < ħ → ∃ c : DecayConstants H, c.μ₀ = μ₀ ∧ c.IsGood δ ∧ ∀ F : ℕ → OrderedBuilding H J, (∀ i, (F i).HasSignature g μ ∧ (F i).B.EnergyLE Λ) →
      ∃ S : DomainSequence F, (∀ i, PointsDecay Φ c (F (S.κ i)).B {x | x ∈ S.T i}) ∧
        ∀ i, SmallWindows (X := NodedSurface.ofNodal ((F (S.κ i)).toNodal (S.added i))) (F (S.κ i)).B Φ ((F (S.κ i)).toNodal (S.added i)).special C₁ W ħ := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_points_smallWindows J hn hN hΦ Λ
  refine ⟨C₁, fun ħ W hħ => ?_⟩
  obtain ⟨K₁, hK₁⟩ := hC₁ ħ W hħ
  obtain ⟨K₂, B, L, ν, μ', M, A, hL, hν, hμ, hMA, key⟩ := exists_points_cylinder_decay J hn hN hΦ δ h0 h2 Λ
  let c : DecayConstants H := ⟨B, L, ν, μ₀, μ', M, A⟩
  refine ⟨c, rfl, ⟨hL, hν, h0, hμ, fun S₀ => (hMA S₀).1, fun S₀ => (hMA S₀).2⟩, fun F hF => ?_⟩
  let inst : ∀ F : OrderedBuilding H J, MeasurableSpace F.X.S := fun F => borel _
  have inst' : ∀ F : OrderedBuilding H J, BorelSpace F.X.S := fun F => ⟨rfl⟩
  let G : ∀ F : OrderedBuilding H J, Set F.X.S → Prop := fun F T => PointsDecay Φ c F.B T ∧ SmallWindows F.B Φ (F.B.special ∪ T) C₁ W ħ
  obtain ⟨S, hS⟩ := exists_domainSequence_of J hn hN g μ Λ (G := G) (fun F T T' h hT => ⟨h.1.mono hT, h.2.mono (union_subset_union_right _ hT)⟩) ⟨K₂ + K₁, fun F _ hΛ => by
      obtain ⟨T, hT, hTs, hd, hcy⟩ := key F.X F.B F.curve hΛ
      obtain ⟨T', hT', hTs', hw⟩ := hK₁ F.X F.B F.curve hΛ
      refine ⟨T ∪ T', (Finset.card_union_le _ _).trans (Nat.add_le_add hT hT'), fun x hx => (Finset.mem_union.1 hx).elim (hTs x) (hTs' x), ?_, ?_⟩
      · exact (show PointsDecay Φ c F.B (T : Set F.X.S) from ⟨hd, hcy⟩).mono fun x hx => Finset.mem_coe.2 (Finset.mem_union_left _ hx)
      · exact hw.mono (union_subset_union_right _ fun x hx => Finset.mem_coe.2 (Finset.mem_union_right _ hx))⟩ F hF
  refine ⟨S, fun i => (hS i).1, fun i => ?_⟩
  have h3 : ((F (S.κ i)).toNodal (S.added i)).special = (F (S.κ i)).B.special ∪ {x | x ∈ S.T i} := ext fun x => (F (S.κ i)).mem_special_toNodal (S.added i)
  rw [h3]
  exact (hS i).2

/-- With the constants `ħ`, `W` of `exists_noNeckLoss_of_windows` no area is lost in the necks of the glued surfaces. -/
theorem exists_domainSequence_noNeckLoss (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (g : ℤ) (μ : ℕ) (Λ : ℝ)
    (F : ℕ → OrderedBuilding H J) (hF : ∀ i, (F i).HasSignature g μ ∧ (F i).B.EnergyLE Λ) : ∃ (c : DecayConstants H) (S : DomainSequence F), c.IsGood δ ∧ (∀ i, PointsDecay Φ c (F (S.κ i)).B {x | x ∈ S.T i}) ∧ NoNeckLoss S.D fun i => (F (S.κ i)).areaOn (S.added i) := by
  obtain ⟨C₁, h3⟩ := exists_domainSequence_windows J hn hN hΦ δ h0 h2 g μ Λ
  obtain ⟨ħ, W, hħ, -, h4⟩ := exists_noNeckLoss_of_windows J hn hN hΦ C₁
  obtain ⟨c, -, hc, h5⟩ := h3 ħ W hħ
  obtain ⟨S, h6, h7⟩ := h5 F hF
  exact ⟨c, S, hc, h6, h4 S.D (fun i => (F (S.κ i)).B) (fun i => (F (S.κ i)).curve) (fun i x hx => ((F (S.κ i)).mem_special_toNodal (S.added i)).2 (Or.inl (BuildingData.punct_subset_special hx))) h7⟩

end SFT.Compactness
