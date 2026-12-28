import SFT.Building.PubCompactness
import SFT.Building.EnergyBound
import SFT.Building.FiniteClasses
import SFT.Building.FiltrationClasses
import SFT.Perturbation.InterleaveClasses

/-!
# The compactness theorem for ordered buildings of bounded height gives `PubCompactness`

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory* (arXiv math/0308183), Sections 5.13, 7.3 and Theorem 10.1.

`OrderedCompactness J` is Theorem 10.1 for sequences of bounded height, with the energy of 5.3 and with ordered marked points and punctures. `PubCompactness J` is for sequences with given periodic orbits at the free punctures and a bound for `∫ u^*ω`,
without orders and without a condition for the height. The step from the first to the second one has four parts.

* *Energy*: `exists_energyLE_bound`, Proposition 5.13.
* *Orders*: the points of each member are listed in an arbitrary way, and the lists are not used for the limit (`OrderedCompactness.exists_pubLim`).
* *Stability*: `isPubBuilding_iff_stab`.
* *Height*. Let `v(c) = 2g - 2 + #(punctures) + #(marked points)` for a non-trivial connected piece `c` of a floor. If `v(c) ≤ 0` then `c` has positive area, genus `≤ 1` and at most two marked points and punctures. The areas of such pieces, with bounded periods and
  bounded area, have a positive lower bound (`OrderedCompactness.exists_least_area`): the statement for height one gives a limit of a sequence of such pieces, and almost all areas of the sequence are equal to the area of the limit. As `v(c) ≥ -2` for all `c` and `∑ v(c) = 2g - 2 + #N + #P + μ`,
  the number of the pieces is bounded, and each floor has a piece (`OrderedCompactness.exists_height_bound`).

Results: **`pubCompactness_of_ordered`** and **`sftCompactness_of_ordered`**. Their hypothesis `OrderedCompactness J` is proved for `2 ≤ n` in `SFT/Compactness/CompactnessTheorem.lean` (`orderedCompactness`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function
open GWMemoir GWMemoir.General

namespace SFT

/-- A noded surface with one piece is a connected noded surface. -/
theorem exists_ofNodal_eq {X : NodedSurface} (h : X.genera.card = 1) : ∃ Z : NodalSurface 0, NodedSurface.ofNodal Z = X := by
  rw [Building.genera_card, Nat.card_eq_one_iff_unique] at h
  obtain ⟨h1, ⟨i⟩⟩ := h
  obtain ⟨q, -⟩ := ConnectedComponents.surjective_coe i
  have h2 : PreconnectedSpace X.Quo := ⟨by
    rw [← eq_univ_of_forall (s := connectedComponent q) fun y => ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim (α := X.PieceIdx) _ _)]
    exact isPreconnected_connectedComponent⟩
  exact ⟨{ X with marked := ⟨Fin.elim0, fun i => i.elim0⟩, marked_not_nodal := fun i => i.elim0, connected := { h2 with toNonempty := ⟨q⟩ } }, rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. Orders and stability -/

/-- **A stable building with orders** of its marked points and free punctures. -/
theorem BuildingData.IsPubBuilding.exists_ordered {X : NodedSurface} {B : BuildingData H X} (h : B.IsPubBuilding J) (hn : 2 ≤ n) (δ : WeightSequence J) :
    ∃ m p q : List X.S, ∃ (h1 : m.Nodup) (h2 : p.Nodup) (h3 : q.Nodup) (h4 : ∀ x, x ∈ m ↔ x ∈ B.mark) (h5 : ∀ x, x ∈ p ↔ x ∈ B.neg) (h6 : ∀ x, x ∈ q ↔ x ∈ B.pos),
      (OrderedBuilding.mk X B h.isCurveBuilding m p q h1 h2 h3 h4 h5 h6).IsStable ∧ m.length = B.mark.ncard := by
  have hs := (BuildingData.isPubBuilding_iff_stab hn δ).1 h
  refine ⟨h.finite_mark.toFinset.toList, h.finite_neg.toFinset.toList, h.finite_pos.toFinset.toList, Finset.nodup_toList _, Finset.nodup_toList _, Finset.nodup_toList _, fun x => by simp, fun x => by simp, fun x => by simp,
    ⟨hs.2.2, fun x h1 h2 => hs.2.1 x h2 h1⟩, ?_⟩
  rw [Finset.length_toList, ncard_eq_toFinset_card _ h.finite_mark]

/-- A stable ordered building is a stable building. -/
theorem OrderedBuilding.IsStable.isPubBuilding {F : OrderedBuilding H J} (h : F.IsStable) (hn : 2 ≤ n) (δ : WeightSequence J) : F.B.IsPubBuilding J :=
  (BuildingData.isPubBuilding_iff_stab hn δ).2 ⟨F.curve, fun x h1 h2 => h.2 x h2 h1, h.1⟩

/-- **The statement without orders**, for sequences of bounded height. -/
theorem OrderedCompactness.exists_pubLim (h : OrderedCompactness J) (hn : 2 ≤ n) (δ : WeightSequence J) {g : ℤ} {μ : ℕ} {Gp : Multiset (OrbitsStar H)} {A : ℝ} {N : ℕ} {X : ℕ → NodedSurface} {Bn : ∀ i, BuildingData H (X i)}
    (hB : ∀ i, (Bn i).IsPubBuilding J ∧ (X i).genera = {g} ∧ (Bn i).mark.ncard = μ ∧ labels (Bn i).pos (Bn i).orbit = Gp ∧ (X i).surfaceIntegral (pullOm H.om (Bn i).u) ≤ A ∧ (Bn i).top ≤ N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Z : NodalSurface 0) (B : BuildingData H (NodedSurface.ofNodal Z)), B.IsPubBuilding J ∧ Nonempty (PubLim (Zn := fun i => X (φ i)) B fun i => Bn (φ i)) := by
  obtain ⟨C, -, hC⟩ := exists_energyLE_bound hn δ
  choose m p q h1 h2 h3 h4 h5 h6 hs hl using fun i => (hB i).1.exists_ordered hn δ
  obtain ⟨φ, hφ, F, hF, L, -⟩ := h δ.isNondegenerate g μ (A + totalPeriod Gp + C * A) (fun i => ⟨X i, Bn i, (hB i).1.isCurveBuilding, m i, p i, q i, h1 i, h2 i, h3 i, h4 i, h5 i, h6 i⟩)
    (fun i => ⟨⟨hs i, (hB i).2.1, (hl i).trans (hB i).2.2.1⟩, (hB i).2.2.2.1 ▸ hC _ _ (hB i).1 A (hB i).2.2.2.2.1⟩) ⟨N, fun i => (hB i).2.2.2.2.2⟩
  have hq := hF.stable.isPubBuilding hn δ
  have hg := hF.genus
  obtain ⟨X₀, B₀, _, _, _, _, _, _, _, _, _, _⟩ := F
  obtain ⟨Z, rfl⟩ := exists_ofNodal_eq (X := X₀) (by rw [hg]; rfl)
  exact ⟨φ, hφ, Z, B₀, hq, ⟨L⟩⟩

/-! ## 2. The least area -/

variable {δ : WeightSequence J}

/-- **Limits of holomorphic buildings of bounded height**, of a given connected type and with bounded area. -/
theorem OrderedCompactness.exists_limit (h : OrderedCompactness J) (hn : 2 ≤ n) {g : ℤ} {μ : ℕ} {Gm Gp : Multiset (OrbitsStar H)} {A : ℝ} {N : ℕ} {α : ℕ → Building H 3 (δ.δ 0).δ}
    (hα : ∀ i, (α i).IsHolomorphic ∧ (α i).type = ({g}, μ, Gm, Gp) ∧ (α i).totalArea ≤ A) (hN : ∀ i, (α i).data.top ≤ N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α₀ : Building H 3 (δ.δ 0).δ, α₀.IsHolomorphic ∧ ∀ 𝒰 : Ultrafilter ℕ, ↑𝒰 ≤ (atTop : Filter ℕ) → Building.ConvergesTo 𝒰 (fun i => α (φ i)) α₀ := by
  have hg : ∀ i, (α i).dom.genera = {g} := fun i => congrArg Prod.fst (hα i).2.1
  choose Z hZ using fun i => exists_ofNodal_eq (X := (α i).dom) (by rw [hg i]; rfl)
  have key : ∀ i, ∃ B : BuildingData H (NodedSurface.ofNodal (Z i)), ∃ hB : B.IsBuilding 3 (δ.δ 0).δ, (⟨_, B, hB⟩ : Building H 3 (δ.δ 0).δ) = α i := fun i => by
    have h1 := hZ i
    generalize α i = β at h1
    obtain ⟨X, B, hB⟩ := β
    change NodedSurface.ofNodal (Z i) = X at h1
    subst h1
    exact ⟨B, hB, rfl⟩
  choose B hB e using key
  obtain rfl : (fun i => (⟨_, B i, hB i⟩ : Building H 3 (δ.δ 0).δ)) = α := funext e
  have hp : ∀ i, (B i).IsPubBuilding J := fun i => (hB i).isPubBuilding hn δ (hα i).1
  obtain ⟨φ, hφ, X, B₀, h0, ⟨P⟩⟩ := h.exists_pubLim hn δ fun i => ⟨hp i, hg i, congrArg (fun t => t.2.1) (hα i).2.1, congrArg (fun t => t.2.2.2) (hα i).2.1, (hα i).2.2, hN i⟩
  obtain ⟨K, hK⟩ := P.convergesTo hn δ h0 (fun i => hp (φ i)) (A := A) fun i => (hα (φ i)).2.2
  exact ⟨fun i => φ (i + K), hφ.comp (strictMono_id.add_const K), ⟨_, B₀, h0.isBuilding hn δ⟩, fun x hx _ => h0.hol x hx, hK⟩

/-- The least area for one type and height one. -/
theorem OrderedCompactness.exists_least_area_type (h : OrderedCompactness J) (hn : 2 ≤ n) (g : ℤ) (μ : ℕ) (Gm Gp : Multiset (OrbitsStar H)) (A : ℝ) :
    ∃ ħ : ℝ, 0 < ħ ∧ ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → γ.type = ({g}, μ, Gm, Gp) → γ.data.top = 0 → 0 < γ.totalArea → γ.totalArea ≤ A → ħ ≤ γ.totalArea := by
  by_contra! hneg
  choose γ h1 h2 h3 h4 h5 h6 using fun i : ℕ => hneg (1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨φ, hφ, α₀, h7, h8⟩ := h.exists_limit hn (fun i => ⟨h1 i, h2 i, h5 i⟩) (N := 0) fun i => (h3 i).le
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨-, -, h9⟩ := (h8 𝒰 h𝒰).type_area hn h𝒰 (fun i => ⟨h1 (φ i), h2 (φ i), h5 (φ i)⟩) h7
  have h10 : Tendsto (fun i => (γ (φ i)).totalArea) 𝒰 (𝓝 0) := by
    refine Tendsto.mono_left ?_ h𝒰
    exact squeeze_zero (fun i => (h4 _).le) (fun i => (h6 _).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have h11 : α₀.totalArea = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (h9.mono fun i hi => hi.symm)) h10
  obtain ⟨i, hi⟩ := h9.exists
  exact (h4 (φ i)).ne' (hi.trans h11)

/-- **The least area** of the connected holomorphic buildings of height one, genus at most `1`, with at most two marked points and with bounded periods, below a given area. -/
theorem OrderedCompactness.exists_least_area (h : OrderedCompactness J) (hn : 2 ≤ n) (T A : ℝ) :
    ∃ ħ : ℝ, 0 < ħ ∧ ∀ (γ : Building H 3 (δ.δ 0).δ) (g : ℤ), γ.IsHolomorphic → γ.type.1 = {g} → 0 ≤ g → g ≤ 1 → γ.type.2.1 ≤ 2 → totalPeriod γ.type.2.2.1 ≤ T → totalPeriod γ.type.2.2.2 ≤ T → γ.data.top = 0 → 0 < γ.totalArea →
      γ.totalArea ≤ A → ħ ≤ γ.totalArea := by
  have hT := finite_totalPeriod_le (H := H) δ.isNondegenerate T
  have hF := (finite_Icc (0 : ℤ) 1).prod ((finite_Iic 2).prod (hT.prod hT))
  have h1 : ∀ t ∈ Icc (0 : ℤ) 1 ×ˢ Iic 2 ×ˢ {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ T} ×ˢ {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ T}, ∀ᶠ ħ : ℝ in 𝓝[>] 0,
      ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → γ.type = ({t.1}, t.2) → γ.data.top = 0 → 0 < γ.totalArea → γ.totalArea ≤ A → ħ ≤ γ.totalArea := fun t _ => by
    obtain ⟨ħ, h0, h2⟩ := h.exists_least_area_type (δ := δ) hn t.1 t.2.1 t.2.2.1 t.2.2.2 A
    filter_upwards [Ioc_mem_nhdsGT h0] with x hx γ a1 a2 a3 a4 a5 using hx.2.trans (h2 γ a1 a2 a3 a4 a5)
  obtain ⟨ħ, h2, h3⟩ := (((eventually_all_finite hF).2 h1).and self_mem_nhdsWithin).exists
  refine ⟨ħ, h3, fun γ g a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => h2 (g, γ.type.2) ⟨⟨a3, a4⟩, a5, ⟨γ.none_notMem_neg, a6⟩, γ.none_notMem_pos, a7⟩ γ a1 (Prod.ext a2 rfl) a8 a9 a10⟩

/-! ## 3. The height -/

/-- **The height is bounded** for the connected holomorphic buildings of a given type with bounded area. -/
theorem OrderedCompactness.exists_height_bound (h : OrderedCompactness J) (hn : 2 ≤ n) (g : ℤ) (μ : ℕ) (Gm Gp : Multiset (OrbitsStar H)) (A : ℝ) :
    ∃ N : ℕ, ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → α.type = ({g}, μ, Gm, Gp) → α.totalArea ≤ A → α.data.top ≤ N := by
  classical
  have hδ := (δ.δ 0).pos
  obtain ⟨C, hC0, hC⟩ := J.exists_dlam_le
  obtain ⟨C', hC0', hC'⟩ := exists_period_bound J
  obtain ⟨ħ, h0, hħ⟩ := h.exists_least_area (δ := δ) hn (totalPeriod Gp + C * A + C' * A) A
  refine ⟨⌈((2 * g - 2 + Multiset.card Gm + Multiset.card Gp + μ : ℤ) : ℝ) + 3 * (A / ħ)⌉₊, fun α hα ht hA => ?_⟩
  have hB := α.isBuilding
  have hpub : α.data.IsPubBuilding J := hB.isPubBuilding hn δ hα
  have hpart : ∀ {V : Set α.dom.S}, IsClopen V → α.data.partArea V ≤ A := fun hV =>
    (hB.partArea_mono le_rfl hδ hV isClopen_univ (subset_univ _)).trans (by rw [Building.totalArea_eq] at hA; exact hA)
  have hA0 : 0 ≤ A := (hB.partArea_nonneg le_rfl hδ isClopen_univ).1.trans (hpart isClopen_univ)
  let γ : α.floorPieces → Building H 3 (δ.δ 0).δ := fun c => Building.pieceBuilding le_rfl hδ c
  have hinv : ∀ c, (γ c).inv = α.data.slab (Building.pieceSet c) (Building.pieceFloor c) (Building.pieceFloor c) := fun c => Building.inv_pieceBuilding le_rfl hδ c
  have hhol : ∀ c, (γ c).IsHolomorphic := fun c => Building.isHolomorphic_restrict _ hα
  have ha : ∀ c, (γ c).inv.1.1 ≤ A := fun c => by rw [hinv]; exact hpart (Building.isPart_pieceSet c).clopen
  have ha0 : ∀ c, 0 ≤ (γ c).inv.1.1 := fun c => ((γ c).isBuilding.partArea_nonneg le_rfl hδ isClopen_univ).1
  -- the invariants of one connected building
  have hv : ∀ (β : Building H 3 (δ.δ 0).δ) (g' : ℤ), β.type.1 = {g'} → -β.inv.1.2.1 + (β.inv.1.2.2 : ℤ) = 2 * g' - 2 + Multiset.card β.type.2.2.1 + Multiset.card β.type.2.2.2 + β.type.2.1 := fun β g' hg => by
    have h1 : β.inv.1.2.2 = β.type.2.1 := congrArg ncard (inter_univ _)
    rw [β.euler_eq, h1, hg, Multiset.map_singleton, Multiset.sum_singleton]
    ring
  -- each piece counts at least `1`
  have key : ∀ c, (1 : ℝ) ≤ ((-(γ c).inv.1.2.1 + ((γ c).inv.1.2.2 : ℤ) : ℤ) : ℝ) + 3 * ((γ c).inv.1.1 / ħ) := fun c => by
    have h3 : 0 ≤ (γ c).inv.1.1 / ħ := div_nonneg (ha0 c) h0.le
    by_cases h1 : 1 ≤ -(γ c).inv.1.2.1 + ((γ c).inv.1.2.2 : ℤ)
    · have h2 : (1 : ℝ) ≤ ((-(γ c).inv.1.2.1 + ((γ c).inv.1.2.2 : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
      linarith
    obtain ⟨x, -, hx⟩ := (γ c).isBuilding.nontrivial 0 (Nat.zero_le _)
    have h4 : 0 < (γ c).inv.1.1 := (ha0 c).lt_of_ne fun h5 => h1 ((γ c).isBuilding.one_le_of_partArea_eq_zero le_rfl hδ isClopen_univ h5.symm (mem_univ x) hx)
    have h5 : Multiset.card (γ c).type.1 = 1 := by
      rw [show (γ c).type.1 = (γ c).dom.genera from rfl, Building.genera_card, Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => ?_⟩, ⟨(γ c).dom.pieceOf x⟩⟩
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
      obtain ⟨a, rfl⟩ := Quot.exists_rep a
      obtain ⟨b, rfl⟩ := Quot.exists_rep b
      exact Building.pieceOf_pieceBuilding _ _ c b a
    obtain ⟨g', hg'⟩ := Multiset.card_eq_one.1 h5
    have h6 : 0 ≤ g' := (γ c).genera_nonneg g' (by rw [hg']; exact Multiset.mem_singleton_self _)
    have h7 := hv (γ c) g' hg'
    have h8 : totalPeriod (γ c).inv.2.2 ≤ totalPeriod Gp + C * A := by
      have h9 := hpub.period_floor_le hn δ hC0 hC (α.data.top - Building.pieceFloor c) (Building.pieceFloor c) (Nat.add_sub_cancel' (hB.floor_le (Building.pieceBase c)))
      have h10 : totalPeriod (γ c).inv.2.2 ≤ totalPeriod (labels (α.data.posAll ∩ {x | α.data.floor x = Building.pieceFloor c}) α.data.orbit) := by
        rw [hinv]
        exact totalPeriod_labels_mono ((hB.finite_punct.subset fun x hx => Or.inl hx).subset inter_subset_left) inter_subset_left _
      have h11 : labels α.data.pos α.data.orbit = Gp := congrArg (fun t => t.2.2.2) ht
      rw [h11] at h9
      have h12 := mul_le_mul_of_nonneg_left (hpart (hB.isClopen_floor fun i => Building.pieceFloor c < i)) hC0
      linarith
    have h9 : totalPeriod (γ c).inv.2.1 ≤ totalPeriod Gp + C * A + C' * A := by
      have h10 := (abs_le.1 (hC' δ (γ c) (hhol c))).1
      have h11 := mul_le_mul_of_nonneg_left (ha c) hC0'
      have h12 := (abs_le.1 (hC' δ (γ c) (hhol c))).2
      linarith
    have h12 := hħ (γ c) g' (hhol c) hg' h6 (by omega) (by omega) h9 (h8.trans (le_add_of_nonneg_right (mul_nonneg hC0' hA0))) (Building.top_pieceBuilding _ _ c) (by rw [Building.totalArea_eq]; exact h4) (by rw [Building.totalArea_eq]; exact ha c)
    rw [Building.totalArea_eq] at h12
    have h13 : 1 ≤ (γ c).inv.1.1 / ħ := (one_le_div h0).2 h12
    have h14 : (-2 : ℝ) ≤ ((-(γ c).inv.1.2.1 + ((γ c).inv.1.2.2 : ℤ) : ℤ) : ℝ) := by
      have : -2 ≤ -(γ c).inv.1.2.1 + ((γ c).inv.1.2.2 : ℤ) := by omega
      exact_mod_cast this
    linarith
  -- the sum over the pieces
  have hs := Building.inv_fst_eq_sum le_rfl hδ α
  have s1 : α.inv.1.1 = ∑ c, (γ c).inv.1.1 := by rw [hs, Prod.fst_sum]
  have s2 : -α.inv.1.2.1 + (α.inv.1.2.2 : ℤ) = ∑ c, (-(γ c).inv.1.2.1 + ((γ c).inv.1.2.2 : ℤ)) := by
    rw [hs, Prod.snd_sum, Prod.fst_sum, Prod.snd_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, Nat.cast_sum]
  have h1 : (Fintype.card α.floorPieces : ℝ) ≤ ((2 * g - 2 + Multiset.card Gm + Multiset.card Gp + μ : ℤ) : ℝ) + 3 * (A / ħ) := by
    have h2 := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset α.floorPieces)) => key c
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← s1, ← Int.cast_sum, ← s2, hv α g (congrArg Prod.fst ht), ht] at h2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
    have h3 : α.inv.1.1 / ħ ≤ A / ħ := div_le_div_of_nonneg_right (hpart isClopen_univ) h0.le
    linarith
  have h2 : α.data.top + 1 ≤ Fintype.card α.floorPieces := by
    rw [← Finset.card_range (α.data.top + 1), ← Finset.card_univ]
    refine (Finset.card_le_card (t := Finset.univ.image fun c : α.floorPieces => Building.pieceFloor c) fun i hi => ?_).trans Finset.card_image_le
    obtain ⟨x, hx, hx'⟩ := hB.nontrivial i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    obtain ⟨c, hc⟩ := Building.exists_pieceSet hx'
    exact Finset.mem_image.2 ⟨c, Finset.mem_univ _, (Building.floor_of_mem_pieceSet hc).symm.trans hx⟩
  have h3 : α.data.top ≤ Fintype.card α.floorPieces := by omega
  exact h3.trans (Nat.cast_le.1 ((h1.trans (Nat.le_ceil _))))

/-! ## 4. The compactness theorem -/

/-- **The compactness theorem for ordered buildings of bounded height implies `PubCompactness`.** -/
theorem pubCompactness_of_ordered (hn : 2 ≤ n) (δ : WeightSequence J) (h : OrderedCompactness J) : PubCompactness J := fun g μ Gm Gp A Z Bn hB => by
  obtain ⟨N, hN⟩ := h.exists_height_bound (δ := δ) hn g μ Gm Gp A
  refine h.exists_pubLim hn δ (g := g) (μ := μ) (Gp := Gp) (A := A) (N := N) fun i => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB i
  have hg : (NodedSurface.ofNodal (Z i)).genera = {g} := (genera_ofNodal (Z i)).trans (by rw [h2])
  exact ⟨h1, hg, h3, h5, h6, hN ⟨_, Bn i, h1.isBuilding hn δ⟩ (fun x hx _ => h1.hol x hx) (Prod.ext hg (Prod.ext h3 (Prod.ext h4 h5))) h6⟩

/-- **The compactness theorem for ordered buildings of bounded height implies `SFTCompactness`**, for every weight sequence. -/
theorem sftCompactness_of_ordered (hn : 2 ≤ n) (h : OrderedCompactness J) (δ : WeightSequence J) : SFTCompactness δ := sftCompactness_of hn (pubCompactness_of_ordered hn δ h) δ

end SFT
