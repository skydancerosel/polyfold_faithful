import SFT.Building.InterleaveGlue

/-!
# Interleaving: the isomorphisms of buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3. Let `α_i` be buildings with one floor whose pieces are the `z_c(i)` and whose other components are standard trivial cylinders.

* **`exists_gluedIso_punct`**: the isomorphism of the glued surface over the interleaved building `B` with the domain of `α` respects the punctures, the marked points and the orbits, if the isomorphisms of the pieces do.
* **`InterleaveData.exists_isRead_iso`**: so the glued surfaces over `B` with the maps of `α_i` are buildings, and they are isomorphic to the `α_i`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev _root_.Polyfold.GroupoidalCategory
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler MarkedSurface

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData CylEnd Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The punctures of a column -/

section Column

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {U : Set (NodedSurface.sigma Y).S} {𝔅 : BuildingDisks B} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S}

/-- All punctures of a column have the same orbit. -/
theorem ColumnData.orbit_eq (T : ColumnData B U 𝔅 a k) (hB : B.IsBuilding 3 (δ.δ 0).δ) : ∀ j ≤ B.top, B.orbit (T.q j) = B.orbit (T.q 0) ∧ B.orbit (T.p j) = B.orbit (T.q 0) := fun j => by
  induction j with
  | zero => exact fun h => ⟨rfl, IsCylPair.orbit_eq hB (T.pair 0 h)⟩
  | succ j ih =>
    intro h
    have h1 : B.orbit (T.q (j + 1)) = B.orbit (T.q 0) := (hB.orbit_iface _ _ (T.iface j h)).symm.trans (ih (by omega)).2
    exact ⟨h1, (IsCylPair.orbit_eq hB (T.pair _ h)).trans h1⟩

/-- The punctures of a column at which nothing is glued are the lowest and the highest one. -/
theorem ColumnData.free_punct (T : ColumnData B U 𝔅 a k) (hB : B.IsBuilding 3 (δ.δ 0).δ) {x : (NodedSurface.sigma Y).S} (hx : x ∈ U) (hs : x ∈ B.special) (hd : x ∈ MultiDisks.dom 𝔅.𝒟 a) :
    x = T.q 0 ∨ x = T.p B.top := by
  have := Fintype.ofFinite I
  obtain ⟨i, hi, h1⟩ := T.cover x hx
  have h2 : x ∈ B.special ∩ connectedComponent (T.q i) := ⟨hs, h1⟩
  rw [special_of_cylPair hB (T.pair i hi)] at h2
  rcases h2 with rfl | rfl
  · obtain rfl := (T.q_mem_dom_iff hB hi).1 hd
    exact .inl rfl
  · rcases hi.lt_or_eq with h3 | rfl
    · exact absurd (DropGluing.at_eq_zero_of_dom hB hd) (T.a_ne i h3)
    · exact .inr rfl

end Column

/-! ## 2. The isomorphism of the domains -/

set_option maxHeartbeats 1600000 in
/-- **The domain of `α` is the glued surface over `B`**, with the punctures, the marked points and the orbits. This is `exists_gluedIso` for isomorphisms `θ_c` which respect the punctures, the marked points and the orbits of the parts. -/
theorem exists_gluedIso_punct {K S : Type} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) {y : K → Building H 3 (δ.δ 0).δ} {f : K → ℕ → ℕ} {col : S → orbits H} {W : K → Set (NodedSurface.sigma Y).S} {ε₀ : ∀ c, (y c).dom.S → (NodedSurface.sigma Y).S}
    {U : S → Set (NodedSurface.sigma Y).S} (hP : IsPlaced B y f col W ε₀ U) {𝔅 : BuildingDisks B} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ}
    {I' : K → Type} [∀ c, Finite (I' c)] {Y' : ∀ c, I' c → NodalSurface 0} {C : ∀ c, BuildingData H (NodedSurface.sigma (Y' c))} (hC : ∀ c, (C c).IsBuilding 3 (δ.δ 0).δ) {𝔅' : ∀ c, BuildingDisks (C c)} {a' : ∀ c, MultiPar (Y' c)} {k' : ∀ c c', AlmostComplexStructure E2 (Y' c c').S}
    (hk' : ∀ c c', ((𝔅' c).𝒟 c').AgreesOn (k' c c')) {ε : ∀ c, (NodedSurface.sigma (Y' c)).S → (NodedSurface.sigma Y).S} (hG : ∀ c, DropGluing B (W c) 0 B.top 𝔅 a k (C c) (𝔅' c) (a' c) (k' c) (ε c) Λ)
    (cyl : ∀ q p, B.IsCylPair q p → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ), (MultiDisks.withK k).IsCylCoord q p φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = Λ q p ∧
      (∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart p).symm w = φ'.symm (w / d₂)) (ha : ∀ z z', B.IsIface z z' → a.at' z ≠ 0)
    {α : Building H 3 (δ.δ 0).δ} (h0 : α.data.top = 0) [α.Partition] (e : K ≃ α.floorPieces) (θ : ∀ c, (MultiDisks.glued (𝔅' c).𝒟 (a' c) (hk' c)).Iso (α.piece (e c)).dom) {κ : S → CylEnd.Sp.S → α.dom.S} (hκ : HasColumns α col κ)
    (hθp : ∀ c ζ, (θ c).φ ζ ∈ (α.piece (e c)).data.posAll ↔ ζ ∈ MultiDisks.proj (𝔅' c).𝒟 (a' c) (hk' c) '' ((C c).posAll ∩ MultiDisks.dom (𝔅' c).𝒟 (a' c)))
    (hθn : ∀ c ζ, (θ c).φ ζ ∈ (α.piece (e c)).data.negAll ↔ ζ ∈ MultiDisks.proj (𝔅' c).𝒟 (a' c) (hk' c) '' ((C c).negAll ∩ MultiDisks.dom (𝔅' c).𝒟 (a' c)))
    (hθm : ∀ c ζ, (θ c).φ ζ ∈ (α.piece (e c)).data.mark ↔ ζ ∈ MultiDisks.proj (𝔅' c).𝒟 (a' c) (hk' c) '' (C c).mark)
    (hθo : ∀ c, ∀ x ∈ (C c).punct, x ∈ MultiDisks.dom (𝔅' c).𝒟 (a' c) → (α.piece (e c)).data.orbit ((θ c).φ (MultiDisks.proj (𝔅' c).𝒟 (a' c) (hk' c) x)) = (C c).orbit x)
    {γ : ∀ s, ColumnData B (U s) 𝔅 a k → EmbeddedLoop E Q} (hγ : ∀ s T, γ s T ∈ (col s).1.reps) (τ : ∀ s, ColumnData B (U s) 𝔅 a k → ℝ) :
    ∃ F : (MultiDisks.glued 𝔅.𝒟 a hk).Iso α.dom,
      ((∀ c, ∃ Φ : (MultiDisks.glued (𝔅' c).𝒟 (a' c) (hk' c)).S → (MultiDisks.glued 𝔅.𝒟 a hk).S, NodedSurface.IsEmb (X := MultiDisks.glued 𝔅.𝒟 a hk) (Y := MultiDisks.glued (𝔅' c).𝒟 (a' c) (hk' c)) Φ ∧
        (∀ p ∈ MultiDisks.dom (𝔅' c).𝒟 (a' c), ε c p ∈ MultiDisks.dom 𝔅.𝒟 a → Φ (MultiDisks.proj (𝔅' c).𝒟 (a' c) (hk' c) p) = MultiDisks.proj 𝔅.𝒟 a hk (ε c p)) ∧
        (∀ ζ ζ', s(Φ ζ, Φ ζ') ∈ (MultiDisks.glued 𝔅.𝒟 a hk).nodes ↔ s(ζ, ζ') ∈ (MultiDisks.glued (𝔅' c).𝒟 (a' c) (hk' c)).nodes) ∧ ∀ ζ, F.φ (Φ ζ) = α.pieceIncl (e c) ((θ c).φ ζ)) ∧
      ∀ s, ∃ T : ColumnData B (U s) 𝔅 a k, T.q 0 ∈ B.neg ∧ B.orbit (T.q 0) = some (col s) ∧ (∀ j ≤ B.top, T.d₁ j * T.d₂ j = Λ (T.q j) (T.p j)) ∧
        ∀ j ≤ B.top, ∀ (w : ℂ) (p : ℝ × ℝ), T.m j * w = expPolar p → (T.φ' j).symm w ∈ MultiDisks.dom 𝔅.𝒟 a →
          α.data.a (F.φ (MultiDisks.proj 𝔅.𝒟 a hk ((T.φ' j).symm w))) = (col s).1.T * p.1 + τ s T ∧ α.data.u (F.φ (MultiDisks.proj 𝔅.𝒟 a hk ((T.φ' j).symm w))) = coverCurve (γ s T) (col s).1.k p.2) ∧
      (∀ ξ, F.φ ξ ∈ α.data.posAll ↔ ξ ∈ MultiDisks.proj 𝔅.𝒟 a hk '' (B.posAll ∩ MultiDisks.dom 𝔅.𝒟 a)) ∧
      (∀ ξ, F.φ ξ ∈ α.data.negAll ↔ ξ ∈ MultiDisks.proj 𝔅.𝒟 a hk '' (B.negAll ∩ MultiDisks.dom 𝔅.𝒟 a)) ∧
      (∀ ξ, F.φ ξ ∈ α.data.mark ↔ ξ ∈ MultiDisks.proj 𝔅.𝒟 a hk '' B.mark) ∧
      ∀ x ∈ B.punct, x ∈ MultiDisks.dom 𝔅.𝒟 a → α.data.orbit (F.φ (MultiDisks.proj 𝔅.𝒟 a hk x)) = B.orbit x := by
  choose Φ p1 p2 p3 p4 p5 p6 p7 using fun c => (hG c).exists_emb_ends hB (hC c) hk (hk' c)
  have hT : ∀ s, ∃ T : ColumnData B (U s) 𝔅 a k, T.q 0 ∈ B.neg ∧ B.orbit (T.q 0) = some (col s) ∧ ∀ j ≤ B.top, T.d₁ j * T.d₂ j = Λ (T.q j) (T.p j) := fun s => by
    obtain ⟨q₀, c1, c2, c3, c4⟩ := hP.col_neg s
    obtain ⟨T, hT, hΛ⟩ := exists_columnData hB (hP.col_range s) Λ (hP.col_trivial s) ⟨c1, Or.inl c2, hB.floor_neg _ c2⟩ c4 (fun q p _ hp => cyl q p hp) fun z z' h _ => ha z z' h
    exact ⟨T, hT ▸ c2, hT ▸ c3, hΛ⟩
  choose T t1 t2 t3 using hT
  choose Ψ q1 q2 q3 q4 q5 q6 using fun s => (T s).exists_emb hB hk (hP.col_range s).clopen
  obtain ⟨κ', h2, h3⟩ := hκ.reparam (fun s => hγ s (T s)) fun s => τ s (T s)
  obtain ⟨g1, g2, g3, g4, g5⟩ := glued_parts (hk := hk) (Φ := Φ) (Ψ := Ψ) hB hP.range hP.col_range hP.disj hP.col_disj hP.col_part hP.cover p2 q2 q5
  obtain ⟨F, hF, hF'⟩ := h2.exists_iso h0 e (X := MultiDisks.glued 𝔅.𝒟 a hk) θ p1 q1 g1 g2 g3 g4 g5 p3
  have hA := fun c => α.agree_piece (e c)
  have hfree := 𝔅.free_subset_core a
  have hS := hB.isShape
  -- the points over the parts and over the columns
  have hinW : ∀ c ζ x, x ∈ MultiDisks.dom 𝔅.𝒟 a → MultiDisks.proj 𝔅.𝒟 a hk x = Φ c ζ → x ∈ W c := fun c ζ x hx h => by
    obtain ⟨w, ⟨hw, hw'⟩, h8⟩ := (p2 c).subset (mem_range_self ζ)
    exact mem_of_proj_eq hB hk (hG c).gluePart hw' hx (h8.trans h.symm) hw
  have hinU : ∀ s z x, x ∈ MultiDisks.dom 𝔅.𝒟 a → MultiDisks.proj 𝔅.𝒟 a hk x = Ψ s z → x ∈ U s := fun s z x hx h => by
    rcases hP.cover x with ⟨c, hc⟩ | ⟨s', hs⟩
    · obtain ⟨ζ, hζ⟩ := (p2 c).superset ⟨x, ⟨hc, hx⟩, rfl⟩
      exact absurd (hζ.trans h) (g4 c s ζ z)
    · obtain ⟨z', hz⟩ := (q2 s').superset ⟨x, ⟨hs, hx⟩, rfl⟩
      exact g3 _ _ _ _ (hz.trans h) ▸ hs
  -- the trivial cylinders
  have hct : ∀ s y, α.data.IsTrivialCyl (κ' s y) := fun s y => (h2.cover _).2 ⟨s, y, rfl⟩
  have hnf : ∀ x x', ¬ α.data.IsIface x x' := fun x x' h => by
    have a1 := α.isBuilding.floor_le x'; have a2 := h.2; omega
  have hpn : ∀ x, x ∈ α.data.posAll → x ∈ α.data.negAll → False := fun x h h' =>
    disjoint_left.1 α.isBuilding.neg_pos (h'.resolve_right fun ⟨_, h⟩ => hnf _ _ h) (h.resolve_right fun ⟨_, h⟩ => hnf _ _ h)
  have hpU : ∀ s z, κ' s z ∈ α.data.posAll ↔ z = p0 := fun s z => by
    refine ⟨fun h => ?_, fun h => h ▸ (h3 s).pos⟩
    rcases (h3 s).special (hct s z) ⟨z, rfl⟩ (punct_subset_special (Or.inl h)) with h1 | rfl
    exacts [h1, (hpn _ h (h3 s).neg).elim]
  have hnU : ∀ s z, κ' s z ∈ α.data.negAll ↔ z = pI := fun s z => by
    refine ⟨fun h => ?_, fun h => h ▸ (h3 s).neg⟩
    rcases (h3 s).special (hct s z) ⟨z, rfl⟩ (punct_subset_special (Or.inr h)) with rfl | h1
    exacts [(hpn _ (h3 s).pos h).elim, h1]
  have hpq : ∀ s, (T s).q 0 ∉ B.posAll := fun s h => by
    have b1 := (T s).pair 0 (Nat.zero_le _)
    exact b1.ne hB (IsCylPair.unique_right hB b1 ⟨b1.1, h, mem_connectedComponent, b1.2.2.2⟩)
  have hnp : ∀ s, (T s).p B.top ∉ B.negAll := fun s h => by
    have b1 := (T s).pair _ le_rfl
    refine b1.ne hB (IsCylPair.unique_left hB b1 ⟨h, b1.2.1, mem_connectedComponent, ?_⟩).symm
    exact (isTrivialCyl_congr (connectedComponent_eq b1.2.2.1)).1 b1.2.2.2
  refine ⟨F, ⟨fun c => ⟨Φ c, p1 c, p4 c, p3 c, hF c⟩, fun s => ⟨T s, t1 s, t2 s, t3 s, fun j hj w p hp hw => ?_⟩⟩, fun ξ => ?_, fun ξ => ?_, fun ξ => ?_, fun x hx hxd => ?_⟩
  · have e1 : F.φ (MultiDisks.proj 𝔅.𝒟 a hk (((T s).φ' j).symm w)) = κ' s (pt p) := by
      rw [← q6 s j hj w hw, hF', hp, show zt.symm (expPolar p) = pt p from polar_z p]
    rw [e1, (h3 s).a, (h3 s).u, cylA_pt, cylU_pt]
    exact ⟨rfl, rfl⟩
  · rcases g1 ξ with ⟨c, ζ, rfl⟩ | ⟨s, z, rfl⟩
    · exact (iff_of_eq (congrArg (· ∈ α.data.posAll) (hF c ζ))).trans (((hA c).pos _).trans ((hθp c ζ).trans (p5 c ζ).symm))
    · refine (iff_of_eq (congrArg (· ∈ α.data.posAll) (hF' s z))).trans ((hpU s z).trans ⟨fun h => ?_, ?_⟩)
      · exact ⟨_, ⟨((T s).pair _ le_rfl).2.1, (q3 s).1⟩, by rw [h]; exact (q3 s).2.symm⟩
      · rintro ⟨x, ⟨hx, hxd⟩, h⟩
        rcases (T s).free_punct hB (hinU s z x hxd h) (punct_subset_special (Or.inl hx)) hxd with rfl | rfl
        · exact (hpq s hx).elim
        · exact (q1 s).injective (h.symm.trans (q3 s).2.symm)
  · rcases g1 ξ with ⟨c, ζ, rfl⟩ | ⟨s, z, rfl⟩
    · exact (iff_of_eq (congrArg (· ∈ α.data.negAll) (hF c ζ))).trans (((hA c).neg _).trans ((hθn c ζ).trans (p6 c ζ).symm))
    · refine (iff_of_eq (congrArg (· ∈ α.data.negAll) (hF' s z))).trans ((hnU s z).trans ⟨fun h => ?_, ?_⟩)
      · exact ⟨_, ⟨((T s).pair _ (Nat.zero_le _)).1, (q4 s).1⟩, by rw [h]; exact (q4 s).2.symm⟩
      · rintro ⟨x, ⟨hx, hxd⟩, h⟩
        rcases (T s).free_punct hB (hinU s z x hxd h) (punct_subset_special (Or.inr hx)) hxd with rfl | rfl
        · exact (q1 s).injective (h.symm.trans (q4 s).2.symm)
        · exact (hnp s hx).elim
  · rcases g1 ξ with ⟨c, ζ, rfl⟩ | ⟨s, z, rfl⟩
    · refine (iff_of_eq (congrArg (· ∈ α.data.mark) (hF c ζ))).trans (((hA c).mark _).trans ((hθm c ζ).trans ⟨?_, ?_⟩))
      · rintro ⟨m, hm, rfl⟩
        have b1 := ((hG c).drop.mark m).2 hm
        have b3 := MultiDisks.core_subset_dom (hfree (Or.inl (Or.inr b1)))
        have b4 := MultiDisks.core_subset_dom ((𝔅' c).free_subset_core (a' c) (Or.inl (Or.inr hm)))
        exact ⟨ε c m, b1, (p4 c m b4 b3).symm⟩
      · rintro ⟨x, hx, h8⟩
        have b1 := MultiDisks.core_subset_dom (hfree (Or.inl (Or.inr hx)))
        have b2 := hinW c ζ x b1 h8
        obtain ⟨m, rfl⟩ := (hG c).drop.range.superset (show x ∈ _ from ⟨b2, (hG c).isRange.floor_le x b2, x, b2, rfl, hB.not_isTrivialCyl_of_mark hx⟩)
        have b3 := ((hG c).drop.mark m).1 hx
        have b4 := MultiDisks.core_subset_dom ((𝔅' c).free_subset_core (a' c) (Or.inl (Or.inr b3)))
        exact ⟨m, b3, (p1 c).injective ((p4 c m b4 b1).trans h8)⟩
    · refine iff_of_false (fun h => ?_) ?_
      · rw [hF' s z] at h
        exact α.isBuilding.not_isTrivialCyl_of_mark h (hct s z)
      · rintro ⟨x, hx, h8⟩
        exact hB.not_isTrivialCyl_of_mark hx (hP.col_trivial s x (hinU s z x (MultiDisks.core_subset_dom (hfree (Or.inl (Or.inr hx)))) h8))
  · have hxc := hS.punct_subset_core hfree ⟨hx, hxd⟩
    rcases hP.cover x with ⟨c, hc⟩ | ⟨s, hs⟩
    · obtain ⟨ζ, hζ⟩ := (p2 c).superset ⟨x, ⟨hc, hxd⟩, rfl⟩
      have b1 : ∃ m ∈ (C c).punct, m ∈ MultiDisks.dom (𝔅' c).𝒟 (a' c) ∧ MultiDisks.proj (𝔅' c).𝒟 (a' c) (hk' c) m = ζ := by
        rcases hx with hx | hx
        · obtain ⟨m, ⟨h1, h1'⟩, h4⟩ := (p5 c ζ).1 ⟨x, ⟨hx, hxd⟩, hζ.symm⟩
          exact ⟨m, Or.inl h1, h1', h4⟩
        · obtain ⟨m, ⟨h1, h1'⟩, h4⟩ := (p6 c ζ).1 ⟨x, ⟨hx, hxd⟩, hζ.symm⟩
          exact ⟨m, Or.inr h1, h1', h4⟩
      obtain ⟨m, h1, h1', rfl⟩ := b1
      obtain ⟨p, b2, -, -, b5, b6⟩ := p7 c m h1 h1'
      obtain rfl := MultiDisks.eq_of_proj_eq hk hxc b2 (hζ.symm.trans b6)
      rw [← hζ, hF c, ← (hA c).orbit, hθo c m h1 h1', b5]
    · rcases (T s).free_punct hB hs (punct_subset_special hx) hxd with rfl | rfl
      · rw [← (q4 s).2, hF', (h3 s).orbit_neg, t2 s]
      · rw [← (q3 s).2, hF', (h3 s).orbit_pos, ((T s).orbit_eq hB _ le_rfl).2, t2 s]

/-! ## 3. The glued data over the interleaved building -/

namespace FamConv

section Glued

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} {𝓕 : BuildingFamily B P₀ F₀} {β : ℝ → ℝ}
  {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-- **The glued data are a building**, isomorphic to a building `α` with one floor, if nothing is left of the interfaces and an isomorphism of the domains respects the punctures, the marked points, the orbits and the maps, up to a constant height. -/
theorem exists_iso_of_top (C : FamConv 𝓕 L β v₀ l αs) {i : ι} (hd : (C.pp i).1 ∈ glueDom hB) (hr : ∀ m, C.r i m ≠ 0) (ha : ∀ z z', B.IsIface z z' → (gluePar (C.pp i).1).at' z ≠ 0) {a₂ : (C.srf i).S → ℝ} {u₂ : (C.srf i).S → Q}
    {α : Building H 3 (δ.δ 0).δ} (h0 : α.data.top = 0) (F : (C.srf i).Iso α.dom) {b : ℝ} (hF : ∀ ζ, a₂ ζ = α.data.a (F.φ ζ) - b ∧ u₂ ζ = α.data.u (F.φ ζ))
    (hp : ∀ ξ, F.φ ξ ∈ α.data.posAll ↔ ξ ∈ 𝓕.prP (C.pp i) '' (B.posAll ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1)))
    (hn : ∀ ξ, F.φ ξ ∈ α.data.negAll ↔ ξ ∈ 𝓕.prP (C.pp i) '' (B.negAll ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1)))
    (hm : ∀ ξ, F.φ ξ ∈ α.data.mark ↔ ξ ∈ 𝓕.prP (C.pp i) '' B.mark)
    (ho : ∀ x ∈ B.punct, x ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) → α.data.orbit (F.φ (𝓕.prP (C.pp i) x)) = B.orbit x) :
    ∃ hb : (𝓕.gluedData (C.pp i) a₂ u₂).IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) α) := by
  set G := 𝓕.gluedData (C.pp i) a₂ u₂ with hG
  have hs := isShape_withAngles 𝓕.𝔅 (hB := hB) (C.pp i).1.2.2
  have hadm := admissible_withAngles (𝔅 := 𝓕.𝔅) hd
  have hk := 𝓕.agrees_parO (C.pp i)
  have hfree := 𝓕.𝔅.free_subset_core (gluePar (C.pp i).1)
  have hGp : G.posAll = 𝓕.prP (C.pp i) '' (B.posAll ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1)) := hs.glue_posAll hk hadm hfree
  have hGn : G.negAll = 𝓕.prP (C.pp i) '' (B.negAll ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1)) := hs.glue_negAll hk hadm hfree
  -- there is one floor
  have hf0 : ∀ j, floorIndex (C.r i) j = 0 := fun j => by
    unfold floorIndex
    exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun m _ h => hr m h.2)
  have hfG : ∀ ζ, G.floor ζ = 0 := fun ζ => hf0 _
  have hfα : ∀ x, α.data.floor x = 0 := fun x => Nat.le_zero.1 ((α.isBuilding.floor_le x).trans h0.le)
  have hiG : ∀ ζ ζ', ¬ G.IsIface ζ ζ' := fun ζ ζ' h => by have := h.2; rw [hfG, hfG] at this; omega
  have hiα : ∀ x x', ¬ α.data.IsIface x x' := fun x x' h => by have := h.2; rw [hfα, hfα] at this; omega
  have e1 : ∀ ζ, ζ ∈ G.pos ↔ ζ ∈ G.posAll := fun ζ => ⟨Or.inl, fun h => h.resolve_right fun ⟨_, h⟩ => hiG _ _ h⟩
  have e2 : ∀ ζ, ζ ∈ G.neg ↔ ζ ∈ G.negAll := fun ζ => ⟨Or.inl, fun h => h.resolve_right fun ⟨_, h⟩ => hiG _ _ h⟩
  have e3 : ∀ x, x ∈ α.data.pos ↔ x ∈ α.data.posAll := fun x => ⟨Or.inl, fun h => h.resolve_right fun ⟨_, h⟩ => hiα _ _ h⟩
  have e4 : ∀ x, x ∈ α.data.neg ↔ x ∈ α.data.negAll := fun x => ⟨Or.inl, fun h => h.resolve_right fun ⟨_, h⟩ => hiα _ _ h⟩
  have hpp : ∀ ζ, F.φ ζ ∈ α.data.posAll ↔ ζ ∈ G.posAll := fun ζ => by rw [hGp]; exact hp ζ
  have hnn : ∀ ζ, F.φ ζ ∈ α.data.negAll ↔ ζ ∈ G.negAll := fun ζ => by rw [hGn]; exact hn ζ
  have hA := α.isBuilding.pull F le_rfl (δ.δ 0).pos
  have hrel : (α.data.pull F).Rel G := by
    refine ⟨Set.ext fun ζ => ((e2 ζ).trans (hnn ζ).symm).trans (e4 _).symm, Set.ext fun ζ => (hm ζ).symm, Set.ext fun ζ => ((e1 ζ).trans (hpp ζ).symm).trans (e3 _).symm,
      funext fun ζ => (hfG ζ).trans (hfα _).symm, funext fun ζ => funext fun ζ' => ?_, fun ζ _ => (hF ζ).2, fun _ => -b, fun ζ _ => (hF ζ).1.trans (sub_eq_add_neg _ _)⟩
    rw [hA.angle_empty ζ ζ' fun h => hiα _ _ ((isIface_pull _ F ζ ζ').1 h)]
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro w ⟨z, z', h1, h2, -⟩
    exact ha z z' h1 h2
  have horb : G.orbit = (α.data.pull F).orbit := funext fun ζ => by
    change G.orbit ζ = α.data.orbit (F.φ ζ)
    by_cases h : ζ ∈ G.punct
    · have h1 : ∃ x ∈ B.punct, x ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) ∧ 𝓕.prP (C.pp i) x = ζ := by
        rcases h with h | h
        · rw [hGp] at h; obtain ⟨x, ⟨h1, h2⟩, h3⟩ := h; exact ⟨x, Or.inl h1, h2, h3⟩
        · rw [hGn] at h; obtain ⟨x, ⟨h1, h2⟩, h3⟩ := h; exact ⟨x, Or.inr h1, h2, h3⟩
      obtain ⟨x, h1, h2, rfl⟩ := h1
      rw [ho x h1 h2]
      exact hs.glue_orbit hk hfree h2
    · have h1 : F.φ ζ ∉ α.data.punct := fun h1 => h (h1.imp (hpp ζ).1 (hnn ζ).1)
      rw [(α.isBuilding.orbit_none _).2 h1]
      obtain ⟨x, hx, rfl⟩ := MultiDisks.exists_rep hk ζ
      refine (hs.glue_orbit hk hfree hx).trans ((hB.orbit_none x).2 fun h2 => h ?_)
      rcases h2 with h2 | h2
      · exact Or.inl (hGp.superset ⟨x, ⟨h2, hx⟩, rfl⟩)
      · exact Or.inr (hGn.superset ⟨x, ⟨h2, hx⟩, rfl⟩)
  have htop : G.top = (α.data.pull F).top := (hf0 _).trans h0.symm
  exact ⟨hA.congr (fun o => ((δ.δ 0).pos o).le) hrel horb htop, ⟨Building.Iso.ofRel F hrel.symm⟩⟩

/-- An isomorphism of a glued building with `β` and the punctures, the marked points and the orbits of `B`. -/
theorem iso_punct (C : FamConv 𝓕 L β v₀ l αs) {i : ι} (hd : (C.pp i).1 ∈ glueDom hB) {a₂ : (C.srf i).S → ℝ} {u₂ : (C.srf i).S → Q} {hb : (𝓕.gluedData (C.pp i) a₂ u₂).IsBuilding 3 (δ.δ 0).δ} {β' : Building H 3 (δ.δ 0).δ}
    (Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) β') :
    (∀ ζ, Θ.φ.φ ζ ∈ β'.data.posAll ↔ ζ ∈ 𝓕.prP (C.pp i) '' (B.posAll ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1))) ∧
    (∀ ζ, Θ.φ.φ ζ ∈ β'.data.negAll ↔ ζ ∈ 𝓕.prP (C.pp i) '' (B.negAll ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1))) ∧
    (∀ ζ, Θ.φ.φ ζ ∈ β'.data.mark ↔ ζ ∈ 𝓕.prP (C.pp i) '' B.mark) ∧
    ∀ x ∈ B.punct, x ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) → β'.data.orbit (Θ.φ.φ (𝓕.prP (C.pp i) x)) = B.orbit x := by
  have hs := isShape_withAngles 𝓕.𝔅 (hB := hB) (C.pp i).1.2.2
  have hadm := admissible_withAngles (𝔅 := 𝓕.𝔅) hd
  have hk := 𝓕.agrees_parO (C.pp i)
  have hfree := 𝓕.𝔅.free_subset_core (gluePar (C.pp i).1)
  refine ⟨fun ζ => ?_, fun ζ => ?_, fun ζ => Set.ext_iff.1 Θ.rel.mark ζ, fun x hx hxd => (Θ.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt _).trans (hs.glue_orbit hk hfree hxd)⟩
  · have e1 := Θ.rel.posAll
    rw [posAll_pull] at e1
    exact (Set.ext_iff.1 e1 ζ).trans (Set.ext_iff.1 (hs.glue_posAll hk hadm hfree) ζ)
  · have e1 := Θ.rel.negAll
    rw [negAll_pull] at e1
    exact (Set.ext_iff.1 e1 ζ).trans (Set.ext_iff.1 (hs.glue_negAll hk hadm hfree) ζ)

end Glued

end FamConv

namespace InterleaveData

variable {K S : Type} [Finite K] {𝒰 : Ultrafilter ℕ} {α : ℕ → Building H 3 (δ.δ 0).δ} [∀ i, (α i).Partition] {e : ∀ i, K ≃ (α i).floorPieces} {col : S → orbits H} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (D : InterleaveData 𝒰 (fun c i => (α i).piece (e i c)) col hβ) {βs : ℕ → Building H 3 (δ.δ 0).δ} (C₀ : FamConv D.𝓕 D.L β D.v₀ (𝒰 : Filter ℕ) βs)

/-- The isomorphism with the piece `c`, with the constant between the heights, the punctures, the marked points and the orbits. -/
theorem eventually_pieceIso_punct (hr : ∀ i, C₀.r i = D.r i) (c : K) : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ (θ : ((D.conv c).srf i).Iso ((α i).piece (e i c)).dom) (t : ℝ),
    ((∀ y, gluedShift (C₀.r i) (flo D.hB (D.ε c y)) = gluedShift ((D.conv c).r i) (flo (D.hC c) y) + t) ∧
      ∀ ζ ∉ ((D.𝓕' c).gluedData ((D.conv c).pp i) ((D.conv c).a' i) ((D.conv c).u' i)).punct, (α i).data.a ((α i).pieceIncl (e i c) (θ.φ ζ)) = (D.conv c).a' i ζ + t + D.base i ∧ (α i).data.u ((α i).pieceIncl (e i c) (θ.φ ζ)) = (D.conv c).u' i ζ) ∧
    (∀ ζ, θ.φ ζ ∈ ((α i).piece (e i c)).data.posAll ↔ ζ ∈ (D.𝓕' c).prP ((D.conv c).pp i) '' ((D.C c).posAll ∩ MultiDisks.dom (D.𝓕' c).𝔅.𝒟 (gluePar ((D.conv c).pp i).1))) ∧
    (∀ ζ, θ.φ ζ ∈ ((α i).piece (e i c)).data.negAll ↔ ζ ∈ (D.𝓕' c).prP ((D.conv c).pp i) '' ((D.C c).negAll ∩ MultiDisks.dom (D.𝓕' c).𝔅.𝒟 (gluePar ((D.conv c).pp i).1))) ∧
    (∀ ζ, θ.φ ζ ∈ ((α i).piece (e i c)).data.mark ↔ ζ ∈ (D.𝓕' c).prP ((D.conv c).pp i) '' (D.C c).mark) ∧
    ∀ x ∈ (D.C c).punct, x ∈ MultiDisks.dom (D.𝓕' c).𝔅.𝒟 (gluePar ((D.conv c).pp i).1) → ((α i).piece (e i c)).data.orbit (θ.φ ((D.𝓕' c).prP ((D.conv c).pp i) x)) = (D.C c).orbit x := by
  filter_upwards [D.lev c, (D.conv c).eventually_dom] with i h hd
  obtain ⟨σ, ⟨hb, Θ, s, h1, h2⟩, h3⟩ := h
  refine ⟨Θ.φ, s - D.base i, ⟨fun y => ?_, fun ζ hζ => ⟨?_, Θ.comm_u ζ hζ⟩⟩, (D.conv c).iso_punct hd Θ⟩
  · have := h3 (flo (D.hC c) y) (flo D.hB (D.ε c y)) (D.placed.floor c y)
    rw [h2, ← hr] at this
    linarith
  · refine (h1 ζ hζ).trans ?_
    ring

set_option maxHeartbeats 1600000 in
/-- **The glued surfaces over `B` with the maps of `α_i` are buildings, isomorphic to the `α_i`.** -/
theorem exists_isRead_iso (h0 : ∀ i, (α i).data.top = 0) (hr : ∀ i, C₀.r i = D.r i) (ha : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), ∀ p, (D.conv c).a i p = C₀.a i ((D.removal c).resNode p))
    (hG : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), DropGluing D.B (D.W c) 0 D.B.top D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) (D.C c) (D.𝓕' c).𝔅 (gluePar ((D.conv c).pp i).1) (D.str' c i) (D.ε c) D.Λ)
    (hκ : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ κ : S → CylEnd.Sp.S → (α i).dom.S, HasColumns (α i) col κ)
    {γ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → EmbeddedLoop E Q} (hγ : ∀ s i T, γ s i T ∈ (col s).1.reps) (τ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → ℝ) :
    ∃ (a₂ : ∀ i, (C₀.srf i).S → ℝ) (u₂ : ∀ i, (C₀.srf i).S → Q), D.IsRead C₀ γ τ a₂ u₂ ∧
      ∀ᶠ i in (𝒰 : Filter ℕ), ∃ hb : (D.𝓕.gluedData (C₀.pp i) (a₂ i) (u₂ i)).IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (α i)) := by
  have hev : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ F : (C₀.srf i).Iso (α i).dom,
      ((∀ c, ∃ Φ : ((D.conv c).srf i).S → (C₀.srf i).S, FamConv.IsLink C₀ (D.conv c) (D.ε c) i Φ ∧ (∀ ζ ζ', s(Φ ζ, Φ ζ') ∈ (C₀.srf i).nodes ↔ s(ζ, ζ') ∈ ((D.conv c).srf i).nodes) ∧
        ∃ t : ℝ, (∀ y, gluedShift (C₀.r i) (flo D.hB (D.ε c y)) = gluedShift ((D.conv c).r i) (flo (D.hC c) y) + t) ∧
          ∀ ζ ∉ ((D.𝓕' c).gluedData ((D.conv c).pp i) ((D.conv c).a' i) ((D.conv c).u' i)).punct, (α i).data.a (F.φ (Φ ζ)) = (D.conv c).a' i ζ + t + D.base i ∧ (α i).data.u (F.φ (Φ ζ)) = (D.conv c).u' i ζ) ∧
      ∀ s, ∃ T : ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i), T.q 0 ∈ D.B.neg ∧ D.B.orbit (T.q 0) = some (col s) ∧ (∀ j ≤ D.B.top, T.d₁ j * T.d₂ j = D.Λ (T.q j) (T.p j)) ∧
        ∀ j ≤ D.B.top, ∀ (w : ℂ) (p : ℝ × ℝ), T.m j * w = expPolar p → (T.φ' j).symm w ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar (C₀.pp i).1) →
          (α i).data.a (F.φ (D.𝓕.prP (C₀.pp i) ((T.φ' j).symm w))) = (col s).1.T * p.1 + (τ s i T + D.base i) ∧ (α i).data.u (F.φ (D.𝓕.prP (C₀.pp i) ((T.φ' j).symm w))) = coverCurve (γ s i T) (col s).1.k p.2) ∧
      ∀ (b : ℝ) (a₂ : (C₀.srf i).S → ℝ) (u₂ : (C₀.srf i).S → Q), (∀ ζ, a₂ ζ = (α i).data.a (F.φ ζ) - b ∧ u₂ ζ = (α i).data.u (F.φ ζ)) →
        ∃ hb : (D.𝓕.gluedData (C₀.pp i) a₂ u₂).IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (α i)) := by
    filter_upwards [eventually_all.2 hG, hκ, D.eventually_cyl C₀, D.eventually_iface_ne C₀ hr, eventually_all.2 (D.eventually_pieceIso_punct C₀ hr), C₀.eventually_dom, D.r_pos] with i h1 h2 h3 ha h6 hd hrp
    obtain ⟨κ, h2⟩ := h2
    choose θ t h7 k1 k2 k3 k4 using h6
    obtain ⟨F, ⟨hF, hF'⟩, m1, m2, m3, m4⟩ := exists_gluedIso_punct D.hB D.placed (D.𝓕.agrees_parO (C₀.pp i)) D.hC (fun c => (D.𝓕' c).agrees_parO ((D.conv c).pp i)) h1 h3 ha (h0 i) (e i) θ h2 k1 k2 k3 k4 (γ := fun s T => γ s i T) (fun s T => hγ s i T) fun s T => τ s i T + D.base i
    refine ⟨F, ⟨fun c => ?_, hF'⟩, fun b a₂ u₂ h => C₀.exists_iso_of_top hd (fun m => by rw [hr]; exact (hrp m).ne') ha (h0 i) F h m1 m2 m3 m4⟩
    obtain ⟨Φ, a1, a2, a3, a4⟩ := hF c
    refine ⟨Φ, ⟨a1, fun y hy hy' => a2 y hy hy'⟩, a3, t c, (h7 c).1, fun ζ hζ => ?_⟩
    rw [a4]
    exact (h7 c).2 ζ hζ
  obtain ⟨a₂, u₂, h⟩ := exists_maps (a := fun i => (α i).data.a) (u := fun i => (α i).data.u) C₀.u' D.base hev
  refine ⟨a₂, u₂, ⟨hr, ha, hG, fun c => ?_, fun s => ?_⟩, ?_⟩
  · filter_upwards [h] with i h
    obtain ⟨F, ⟨⟨h1, -⟩, -⟩, h2⟩ := h
    obtain ⟨Φ, h3, h4, t, h5, h6⟩ := h1 c
    refine ⟨Φ, h3, h4, t, h5, fun ζ hζ => ?_⟩
    obtain ⟨h7, h8⟩ := h6 ζ hζ
    exact ⟨add_right_cancel ((h2 _).1.symm.trans h7), (h2 _).2.symm.trans h8⟩
  · filter_upwards [h] with i h
    obtain ⟨F, ⟨⟨-, h1⟩, -⟩, h2⟩ := h
    obtain ⟨T, h3, h4, h5, h6⟩ := h1 s
    refine ⟨T, h3, h4, h5, fun j hj w p hp hw => ?_⟩
    obtain ⟨h7, h8⟩ := h6 j hj w p hp hw
    exact ⟨add_right_cancel ((h2 _).1.symm.trans (h7.trans (add_assoc _ _ _).symm)), (h2 _).2.symm.trans h8⟩
  · filter_upwards [h] with i h
    obtain ⟨F, ⟨-, h1⟩, h2⟩ := h
    exact h1 (D.base i) _ _ fun ζ => ⟨eq_sub_of_add_eq (h2 ζ).1.symm, (h2 ζ).2.symm⟩

end InterleaveData

end SFT
