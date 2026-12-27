import SFT.Building.InterleaveRead
import SFT.Building.InterleaveDomain

/-!
# Interleaving: the domains

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3. Let `α_i` be buildings with one floor whose pieces are the `z_c(i)` and whose other components are standard trivial cylinders.

* `HasColumns.reparam`: the heights and the loops of the trivial cylinders may be prescribed.
* `HasColumns.exists_iso`, **`exists_gluedIso`**: the glued surface over the interleaved building `B` is isomorphic to the domain of `α`. Over the part `W_c` the isomorphism is the one of the piece `c`, over the column `U_s` it is a parametrization of a trivial cylinder.
* **`InterleaveData.exists_isRead`**: so the maps of `α_i` are maps on the glued surfaces over `B` with the property `IsRead`.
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

/-- **The trivial cylinders of a building**, indexed by `S`, with orbits `col` and standard parametrizations. -/
structure HasColumns {S : Type} (α : Building H 3 (δ.δ 0).δ) (col : S → orbits H) (κ : S → CylEnd.Sp.S → α.dom.S) : Prop where
  std s : ∃ γ ∈ (col s).1.reps, ∃ c : ℝ, IsStd α (col s) γ c (κ s)
  disj s s' y y' : κ s y = κ s' y' → s = s'
  cover x : α.data.IsTrivialCyl x ↔ ∃ s, x ∈ range (κ s)

/-- The height and the loop of a trivial cylinder may be prescribed. -/
theorem Building.IsStd.reparam {α : Building H 3 (δ.δ 0).δ} {P : orbits H} {γ γ' : EmbeddedLoop E Q} {c : ℝ} {κ : CylEnd.Sp.S → α.dom.S} (h : IsStd α P γ c κ) (hγ : γ ∈ P.1.reps) (hγ' : γ' ∈ P.1.reps) (c' : ℝ) :
    ∃ κ' : CylEnd.Sp.S → α.dom.S, IsStd α P γ' c' κ' ∧ range κ' = range κ := by
  obtain ⟨t, ht⟩ := (P.1.mem_reps_iff hγ).1 hγ'
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hk0 : (P.1.k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := P.1.one_le; omega)
  let q : ℝ × ℝ := ((c' - c) / P.1.T, t / P.1.k)
  have hT : P.1.T * q.1 = c' - c := mul_div_cancel₀ _ P.1.T_pos.ne'
  have hr : range (fun y => κ ((shift q).φ y)) = range κ := (range_comp κ (shift q).φ).trans (by rw [(shift q).surjective.range_eq, image_univ])
  refine ⟨fun y => κ ((shift q).φ y), ⟨h.emb.comp (isEmb_iso (shift q)), ?_, ?_, ?_, ?_, fun p => ?_, fun p => ?_⟩, hr⟩
  · change κ ((shift q).φ p0) ∈ _; rw [shift_p0]; exact h.pos
  · change κ ((shift q).φ pI) ∈ _; rw [shift_pI]; exact h.neg
  · change α.data.orbit (κ ((shift q).φ p0)) = _; rw [shift_p0]; exact h.orbit_pos
  · change α.data.orbit (κ ((shift q).φ pI)) = _; rw [shift_pI]; exact h.orbit_neg
  · change α.data.a (κ ((shift q).φ (pt p))) = _
    rw [shift_pt, h.a, ← shift_pt, cylA_shift, hT]; ring
  · change α.data.u (κ ((shift q).φ (pt p))) = _
    rw [shift_pt, h.u, cylU_pt, cylU_pt, CylEnd.coverCurve_nsmul, CylEnd.coverCurve_nsmul, ht, Prod.snd_add, AddCircle.coe_add, smul_add, ← AddCircle.coe_nsmul (n := P.1.k) (x := q.2), nsmul_eq_mul]
    refine congrArg (fun x : S¹ => γ.1 (P.1.k • (p.2 : S¹) + x)) ?_
    exact congrArg _ (mul_div_cancel₀ _ hk0)

/-- **The heights and the loops of all trivial cylinders may be prescribed.** -/
theorem HasColumns.reparam {S : Type} {α : Building H 3 (δ.δ 0).δ} {col : S → orbits H} {κ : S → CylEnd.Sp.S → α.dom.S} (h : HasColumns α col κ) {γ : S → EmbeddedLoop E Q} (hγ : ∀ s, γ s ∈ (col s).1.reps) (τ : S → ℝ) :
    ∃ κ' : S → CylEnd.Sp.S → α.dom.S, HasColumns α col κ' ∧ ∀ s, IsStd α (col s) (γ s) (τ s) (κ' s) := by
  have h1 : ∀ s, ∃ κ' : CylEnd.Sp.S → α.dom.S, IsStd α (col s) (γ s) (τ s) κ' ∧ range κ' = range (κ s) := fun s => by
    obtain ⟨γ₀, h0, c, h1⟩ := h.std s
    exact h1.reparam h0 (hγ s) (τ s)
  choose κ' h2 h3 using h1
  refine ⟨κ', ⟨fun s => ⟨γ s, hγ s, τ s, h2 s⟩, fun s s' y y' e => ?_, fun x => ?_⟩, h2⟩
  · obtain ⟨w, hw⟩ := (h3 s).subset ⟨y, rfl⟩
    obtain ⟨w', hw'⟩ := (h3 s').subset ⟨y', rfl⟩
    exact h.disj s s' w w' (hw.trans (e.trans hw'.symm))
  · simp only [h.cover x, h3]

/-- The choice of the maps, for almost all `i`. -/
theorem _root_.SFT.exists_maps {ι : Type} {l : Filter ι} {X X' : ι → NodedSurface} {a : ∀ i, (X' i).S → ℝ} {u : ∀ i, (X' i).S → Q} (u₀ : ∀ i, (X i).S → Q) (b : ι → ℝ) {P : ∀ i, (X i).Iso (X' i) → Prop} (h : ∀ᶠ i in l, ∃ F, P i F) :
    ∃ (a₂ : ∀ i, (X i).S → ℝ) (u₂ : ∀ i, (X i).S → Q), ∀ᶠ i in l, ∃ F, P i F ∧ ∀ ζ, a i (F.φ ζ) = a₂ i ζ + b i ∧ u i (F.φ ζ) = u₂ i ζ := by
  classical
  have h1 : ∀ i, ∃ (a₂ : (X i).S → ℝ) (u₂ : (X i).S → Q), (∃ F, P i F) → ∃ F, P i F ∧ ∀ ζ, a i (F.φ ζ) = a₂ ζ + b i ∧ u i (F.φ ζ) = u₂ ζ := fun i => by
    by_cases h2 : ∃ F, P i F
    · obtain ⟨F, hF⟩ := h2
      exact ⟨fun ζ => a i (F.φ ζ) - b i, fun ζ => u i (F.φ ζ), fun _ => ⟨F, hF, fun ζ => ⟨(sub_add_cancel _ _).symm, rfl⟩⟩⟩
    · exact ⟨fun _ => 0, u₀ i, fun h => absurd h h2⟩
  choose a₂ u₂ h2 using h1
  exact ⟨a₂, u₂, h.mono h2⟩

/-- **A surface which is put together from the pieces and the trivial cylinders of `α`** is isomorphic to the domain of `α`. -/
theorem HasColumns.exists_iso {K S : Type} {α : Building H 3 (δ.δ 0).δ} {col : S → orbits H} {κ : S → CylEnd.Sp.S → α.dom.S} (h2 : HasColumns α col κ) (h0 : α.data.top = 0) [α.Partition] (e : K ≃ α.floorPieces) {X : NodedSurface} {Z : K → NodedSurface}
    (θ : ∀ c, (Z c).Iso (α.piece (e c)).dom) {Φ : ∀ c, (Z c).S → X.S} {Ψ : S → CylEnd.Sp.S → X.S} (p1 : ∀ c, NodedSurface.IsEmb (X := X) (Y := Z c) (Φ c)) (q1 : ∀ s, NodedSurface.IsEmb (X := X) (Y := CylEnd.Sp) (Ψ s))
    (g3 : ∀ x, (∃ c z, Φ c z = x) ∨ ∃ s z, Ψ s z = x) (g5 : ∀ c c' z z', Φ c z = Φ c' z' → c = c') (g5' : ∀ s s' z z', Ψ s z = Ψ s' z' → s = s') (g5'' : ∀ c s z z', Φ c z ≠ Ψ s z')
    (g6 : ∀ x x', s(x, x') ∈ X.nodes → ∃ c z z', Φ c z = x ∧ Φ c z' = x') (p3 : ∀ c z z', s(Φ c z, Φ c z') ∈ X.nodes ↔ s(z, z') ∈ (Z c).nodes) :
    ∃ F : X.Iso α.dom, (∀ c z, F.φ (Φ c z) = α.pieceIncl (e c) ((θ c).φ z)) ∧ ∀ s z, F.φ (Ψ s z) = κ s z := by
  have f0 : ∀ x, α.data.floor x = 0 := fun x => Nat.le_zero.1 ((α.isBuilding.floor_le x).trans h0.le)
  have hA := fun c => α.agree_piece (e c)
  have hAr : ∀ c, range (α.pieceIncl (e c)) = pieceSet (e c) := fun c => α.dom.range_incl _
  have hcol : ∀ s y, α.data.IsTrivialCyl (κ s y) := fun s y => (h2.cover _).2 ⟨s, y, rfl⟩
  have hnκ : ∀ s y, κ s y ∉ α.dom.nodalPts := fun s y hy => by
    obtain ⟨γ, -, c, hs⟩ := h2.std s
    have f1 : ∀ x x', ¬ α.data.IsIface x x' := fun x x' h => by have := h.2; rw [f0, f0] at this; omega
    rcases hs.special (hcol s y) ⟨y, rfl⟩ (Or.inr hy) with rfl | rfl
    · exact disjoint_left.1 α.isBuilding.free_nodal (Or.inr (hs.pos.resolve_right fun ⟨_, h⟩ => f1 _ _ h)) hy
    · exact disjoint_left.1 α.isBuilding.free_nodal (Or.inl (Or.inl (hs.neg.resolve_right fun ⟨_, h⟩ => f1 _ _ h))) hy
  have hsurj : ∀ x, ¬ α.data.IsTrivialCyl x → ∃ c z, α.pieceIncl (e c) ((θ c).φ z) = x := fun x ht => by
    obtain ⟨b, hb'⟩ := exists_pieceSet ht
    obtain ⟨c, rfl⟩ := e.surjective b
    obtain ⟨w, rfl⟩ := (hAr c).superset hb'
    obtain ⟨z, rfl⟩ := (θ c).φ.surjective w
    exact ⟨c, z, rfl⟩
  have hmem : ∀ c z, α.pieceIncl (e c) ((θ c).φ z) ∈ pieceSet (e c) := fun c z => (hAr c).subset ⟨_, rfl⟩
  refine NodedSurface.IsEmb.exists_iso_of_two (X := X) (X' := α.dom) (Z := Z) (T := CylEnd.Sp) (Φ := Φ) (Φ' := fun c ζ => α.pieceIncl (e c) ((θ c).φ ζ)) (Ψ := Ψ) (Ψ' := κ) p1
    (fun c => (hA c).emb.comp (isEmb_iso (θ c))) q1 (fun s => ?_) g3 (fun x => ?_) g5 g5' g5'' (fun c c' z z' h => ?_) h2.disj (fun c s z z' h => ?_) g6 (fun x x' h => ?_) fun c z z' => ?_
  · obtain ⟨γ, -, c, hs⟩ := h2.std s; exact hs.emb
  · by_cases ht : α.data.IsTrivialCyl x
    · obtain ⟨s, y, hy⟩ := (h2.cover x).1 ht; exact .inr ⟨s, y, hy⟩
    · exact .inl (hsurj x ht)
  · by_contra hne
    have h' : α.pieceIncl (e c) ((θ c).φ z) = α.pieceIncl (e c') ((θ c').φ z') := h
    exact disjoint_left.1 (pieceSet_disjoint fun h' => hne (e.injective h')) (hmem c z) (h' ▸ hmem c' z')
  · have h' : α.pieceIncl (e c) ((θ c).φ z) = κ s z' := h
    exact not_isTrivialCyl_of_mem_pieceSet (hmem c z) (h' ▸ hcol s z')
  · have ht : ¬ α.data.IsTrivialCyl x := fun ht => by
      obtain ⟨s, y, rfl⟩ := (h2.cover x).1 ht
      exact hnκ s y ⟨_, h, Sym2.mem_mk_left _ _⟩
    obtain ⟨c, z, rfl⟩ := hsurj x ht
    obtain ⟨w, rfl⟩ := (hA c).node_mem _ x' ⟨h, by rw [f0, f0]⟩
    obtain ⟨z', rfl⟩ := (θ c).φ.surjective w
    exact ⟨c, z, z', rfl, rfl⟩
  · exact (p3 c z z').trans (((θ c).mem_nodes_iff z z').symm.trans ((hA c).nodes _ _).symm)

/-- **The domain of `α` is the glued surface over `B`.** Here `B` consists of the parts `W_c` and the columns `U_s`; the parts of the glued surface over the `W_c` are the domains of the pieces of `α` by `θ_c`, and all other components of `α` are trivial cylinders. The heights `τ_s` and the loops `γ_s` in the description of the maps over `U_s`
may be prescribed, also depending on the coordinates. -/
theorem exists_gluedIso {K S : Type} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) {y : K → Building H 3 (δ.δ 0).δ} {f : K → ℕ → ℕ} {col : S → orbits H} {W : K → Set (NodedSurface.sigma Y).S} {ε₀ : ∀ c, (y c).dom.S → (NodedSurface.sigma Y).S}
    {U : S → Set (NodedSurface.sigma Y).S} (hP : IsPlaced B y f col W ε₀ U) {𝔅 : BuildingDisks B} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ}
    {I' : K → Type} [∀ c, Finite (I' c)] {Y' : ∀ c, I' c → NodalSurface 0} {C : ∀ c, BuildingData H (NodedSurface.sigma (Y' c))} (hC : ∀ c, (C c).IsBuilding 3 (δ.δ 0).δ) {𝔅' : ∀ c, BuildingDisks (C c)} {a' : ∀ c, MultiPar (Y' c)} {k' : ∀ c c', AlmostComplexStructure E2 (Y' c c').S}
    (hk' : ∀ c c', ((𝔅' c).𝒟 c').AgreesOn (k' c c')) {ε : ∀ c, (NodedSurface.sigma (Y' c)).S → (NodedSurface.sigma Y).S} (hG : ∀ c, DropGluing B (W c) 0 B.top 𝔅 a k (C c) (𝔅' c) (a' c) (k' c) (ε c) Λ)
    (cyl : ∀ q p, B.IsCylPair q p → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ), (MultiDisks.withK k).IsCylCoord q p φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = Λ q p ∧
      (∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart p).symm w = φ'.symm (w / d₂)) (ha : ∀ z z', B.IsIface z z' → a.at' z ≠ 0)
    {α : Building H 3 (δ.δ 0).δ} (h0 : α.data.top = 0) [α.Partition] (e : K ≃ α.floorPieces) (θ : ∀ c, (MultiDisks.glued (𝔅' c).𝒟 (a' c) (hk' c)).Iso (α.piece (e c)).dom) {κ : S → CylEnd.Sp.S → α.dom.S} (hκ : HasColumns α col κ)
    {γ : ∀ s, ColumnData B (U s) 𝔅 a k → EmbeddedLoop E Q} (hγ : ∀ s T, γ s T ∈ (col s).1.reps) (τ : ∀ s, ColumnData B (U s) 𝔅 a k → ℝ) :
    ∃ F : (MultiDisks.glued 𝔅.𝒟 a hk).Iso α.dom,
      (∀ c, ∃ Φ : (MultiDisks.glued (𝔅' c).𝒟 (a' c) (hk' c)).S → (MultiDisks.glued 𝔅.𝒟 a hk).S, NodedSurface.IsEmb (X := MultiDisks.glued 𝔅.𝒟 a hk) (Y := MultiDisks.glued (𝔅' c).𝒟 (a' c) (hk' c)) Φ ∧
        (∀ p ∈ MultiDisks.dom (𝔅' c).𝒟 (a' c), ε c p ∈ MultiDisks.dom 𝔅.𝒟 a → Φ (MultiDisks.proj (𝔅' c).𝒟 (a' c) (hk' c) p) = MultiDisks.proj 𝔅.𝒟 a hk (ε c p)) ∧
        (∀ ζ ζ', s(Φ ζ, Φ ζ') ∈ (MultiDisks.glued 𝔅.𝒟 a hk).nodes ↔ s(ζ, ζ') ∈ (MultiDisks.glued (𝔅' c).𝒟 (a' c) (hk' c)).nodes) ∧ ∀ ζ, F.φ (Φ ζ) = α.pieceIncl (e c) ((θ c).φ ζ)) ∧
      ∀ s, ∃ T : ColumnData B (U s) 𝔅 a k, T.q 0 ∈ B.neg ∧ B.orbit (T.q 0) = some (col s) ∧ (∀ j ≤ B.top, T.d₁ j * T.d₂ j = Λ (T.q j) (T.p j)) ∧
        ∀ j ≤ B.top, ∀ (w : ℂ) (p : ℝ × ℝ), T.m j * w = expPolar p → (T.φ' j).symm w ∈ MultiDisks.dom 𝔅.𝒟 a →
          α.data.a (F.φ (MultiDisks.proj 𝔅.𝒟 a hk ((T.φ' j).symm w))) = (col s).1.T * p.1 + τ s T ∧ α.data.u (F.φ (MultiDisks.proj 𝔅.𝒟 a hk ((T.φ' j).symm w))) = coverCurve (γ s T) (col s).1.k p.2 := by
  choose Φ p1 p2 p3 p4 p5 using fun c => (hG c).exists_emb hB (hC c) hk (hk' c)
  have hT : ∀ s, ∃ T : ColumnData B (U s) 𝔅 a k, T.q 0 ∈ B.neg ∧ B.orbit (T.q 0) = some (col s) ∧ ∀ j ≤ B.top, T.d₁ j * T.d₂ j = Λ (T.q j) (T.p j) := fun s => by
    obtain ⟨q₀, c1, c2, c3, c4⟩ := hP.col_neg s
    obtain ⟨T, hT, hΛ⟩ := exists_columnData hB (hP.col_range s) Λ (hP.col_trivial s) ⟨c1, Or.inl c2, hB.floor_neg _ c2⟩ c4 (fun q p _ hp => cyl q p hp) fun z z' h _ => ha z z' h
    exact ⟨T, hT ▸ c2, hT ▸ c3, hΛ⟩
  choose T t1 t2 t3 using hT
  choose Ψ q1 q2 q3 q4 q5 q6 using fun s => (T s).exists_emb hB hk (hP.col_range s).clopen
  obtain ⟨κ', h2, h3⟩ := hκ.reparam (fun s => hγ s (T s)) fun s => τ s (T s)
  obtain ⟨g1, g2, g3, g4, g5⟩ := glued_parts (hk := hk) (Φ := Φ) (Ψ := Ψ) hB hP.range hP.col_range hP.disj hP.col_disj hP.col_part hP.cover p2 q2 q5
  obtain ⟨F, hF, hF'⟩ := h2.exists_iso h0 e (X := MultiDisks.glued 𝔅.𝒟 a hk) θ p1 q1 g1 g2 g3 g4 g5 p3
  refine ⟨F, fun c => ⟨Φ c, p1 c, p4 c, p3 c, hF c⟩, fun s => ⟨T s, t1 s, t2 s, t3 s, fun j hj w p hp hw => ?_⟩⟩
  have e1 : F.φ (MultiDisks.proj 𝔅.𝒟 a hk (((T s).φ' j).symm w)) = κ' s (pt p) := by
    rw [← q6 s j hj w hw, hF', hp, show zt.symm (expPolar p) = pt p from polar_z p]
  rw [e1, (h3 s).a, (h3 s).u, cylA_pt, cylU_pt]
  exact ⟨rfl, rfl⟩

namespace InterleaveData

variable {K S : Type} [Finite K] {𝒰 : Ultrafilter ℕ} {α : ℕ → Building H 3 (δ.δ 0).δ} [∀ i, (α i).Partition] {e : ∀ i, K ≃ (α i).floorPieces} {col : S → orbits H} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (D : InterleaveData 𝒰 (fun c i => (α i).piece (e i c)) col hβ) {βs : ℕ → Building H 3 (δ.δ 0).δ} (C₀ : FamConv D.𝓕 D.L β D.v₀ (𝒰 : Filter ℕ) βs)

/-- The hypotheses on the coordinates of the cylinders, at the parameters of the sequence. -/
theorem eventually_cyl : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ q p, D.B.IsCylPair q p → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma D.Y).S ℂ) (d₁ d₂ : ℂ), (MultiDisks.withK (D.str C₀ i)).IsCylCoord q p φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = D.Λ q p ∧
    (∀ w : ℂ, ‖w‖ < 1 → (D.𝓕.𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (D.𝓕.𝔅.chart p).symm w = φ'.symm (w / d₂) := by
  have h0 : Tendsto (fun i => C₀.pp i) (𝒰 : Filter ℕ) (𝓝 (D.𝓕.pZero D.N D.hB (ZSp.mk (ZSp.par D.v₀) 0))) := (C₀.r_lim.prodMk_nhds (C₀.a_lim.prodMk_nhds (C₀.P_lim.prodMk_nhds tendsto_const_nhds))).prodMk_nhds C₀.v_lim
  have hO : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ b, D.𝓕.famPar (C₀.pp i) b ∈ (D.𝓕.T.F b).O := eventually_all.2 fun b =>
    ((D.𝓕.tendsto_famPar (hB := D.hB) _ b).comp h0).eventually ((D.𝓕.T.F b).isOpen_O.mem_nhds (D.𝓕.T.F b).zero_mem)
  have hV : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ b, C₀.v i b ∈ (D.𝓕.S.G b).𝔡.V := eventually_all.2 fun b =>
    (((continuous_apply b).tendsto _).comp C₀.v_lim).eventually ((D.𝓕.S.G b).𝔡.isOpen_V.mem_nhds (D.𝓕.S.G b).𝔡.zero_mem)
  filter_upwards [hO, hV] with i h1 h2 q p hp
  have h3 : ∀ b, (D.𝓕.parO (C₀.pp i) b).1.2 = C₀.v i b := fun b => D.𝓕.parO_snd (h1 b)
  have h4 : D.str C₀ i = fun b => (D.𝓕.S.G b).𝔡.j (C₀.v i b) := funext fun b => congrArg (D.𝓕.S.G b).𝔡.j (h3 b)
  rw [h4]
  exact D.factor (C₀.v i) h2 q p hp

/-- The isomorphism with the piece `c`, with the constant between the heights. -/
theorem eventually_pieceIso (hr : ∀ i, C₀.r i = D.r i) (c : K) : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ (θ : ((D.conv c).srf i).Iso ((α i).piece (e i c)).dom) (t : ℝ),
    (∀ y, gluedShift (C₀.r i) (flo D.hB (D.ε c y)) = gluedShift ((D.conv c).r i) (flo (D.hC c) y) + t) ∧
      ∀ ζ ∉ ((D.𝓕' c).gluedData ((D.conv c).pp i) ((D.conv c).a' i) ((D.conv c).u' i)).punct, (α i).data.a ((α i).pieceIncl (e i c) (θ.φ ζ)) = (D.conv c).a' i ζ + t + D.base i ∧ (α i).data.u ((α i).pieceIncl (e i c) (θ.φ ζ)) = (D.conv c).u' i ζ := by
  filter_upwards [D.lev c] with i h
  obtain ⟨σ, ⟨hb, Θ, s, h1, h2⟩, h3⟩ := h
  refine ⟨Θ.φ, s - D.base i, fun y => ?_, fun ζ hζ => ⟨?_, Θ.comm_u ζ hζ⟩⟩
  · have := h3 (flo (D.hC c) y) (flo D.hB (D.ε c y)) (D.placed.floor c y)
    rw [h2, ← hr] at this
    linarith
  · refine (h1 ζ hζ).trans ?_
    ring

/-- The glued parameters at the interfaces are not zero. -/
theorem eventually_iface_ne (hr : ∀ i, C₀.r i = D.r i) : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ z z', D.B.IsIface z z' → (gluePar (C₀.pp i).1).at' z ≠ 0 := by
  filter_upwards [C₀.eventually_dom, D.r_pos] with i h4 h5 z z' h
  rw [show (gluePar (C₀.pp i).1).at' z = _ from gluePar_iface_eq h4 ⟨(z, z'), h⟩ (by rw [show (C₀.pp i).1.1 = C₀.r i from rfl, hr]; exact (h5 _).ne'), expPolar]
  exact Complex.exp_ne_zero _

set_option maxHeartbeats 800000 in
/-- The glued surfaces over `B` are the domains of the `α_i`, and the maps in this description. -/
theorem eventually_iso (h0 : ∀ i, (α i).data.top = 0) (hr : ∀ i, C₀.r i = D.r i)
    (hG : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), DropGluing D.B (D.W c) 0 D.B.top D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) (D.C c) (D.𝓕' c).𝔅 (gluePar ((D.conv c).pp i).1) (D.str' c i) (D.ε c) D.Λ)
    (hκ : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ κ : S → CylEnd.Sp.S → (α i).dom.S, HasColumns (α i) col κ)
    {γ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → EmbeddedLoop E Q} (hγ : ∀ s i T, γ s i T ∈ (col s).1.reps) (τ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → ℝ) :
    ∀ᶠ i in (𝒰 : Filter ℕ), ∃ F : (C₀.srf i).Iso (α i).dom,
      (∀ c, ∃ Φ : ((D.conv c).srf i).S → (C₀.srf i).S, FamConv.IsLink C₀ (D.conv c) (D.ε c) i Φ ∧ (∀ ζ ζ', s(Φ ζ, Φ ζ') ∈ (C₀.srf i).nodes ↔ s(ζ, ζ') ∈ ((D.conv c).srf i).nodes) ∧
        ∃ t : ℝ, (∀ y, gluedShift (C₀.r i) (flo D.hB (D.ε c y)) = gluedShift ((D.conv c).r i) (flo (D.hC c) y) + t) ∧
          ∀ ζ ∉ ((D.𝓕' c).gluedData ((D.conv c).pp i) ((D.conv c).a' i) ((D.conv c).u' i)).punct, (α i).data.a (F.φ (Φ ζ)) = (D.conv c).a' i ζ + t + D.base i ∧ (α i).data.u (F.φ (Φ ζ)) = (D.conv c).u' i ζ) ∧
      ∀ s, ∃ T : ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i), T.q 0 ∈ D.B.neg ∧ D.B.orbit (T.q 0) = some (col s) ∧ (∀ j ≤ D.B.top, T.d₁ j * T.d₂ j = D.Λ (T.q j) (T.p j)) ∧
        ∀ j ≤ D.B.top, ∀ (w : ℂ) (p : ℝ × ℝ), T.m j * w = expPolar p → (T.φ' j).symm w ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar (C₀.pp i).1) →
          (α i).data.a (F.φ (D.𝓕.prP (C₀.pp i) ((T.φ' j).symm w))) = (col s).1.T * p.1 + (τ s i T + D.base i) ∧ (α i).data.u (F.φ (D.𝓕.prP (C₀.pp i) ((T.φ' j).symm w))) = coverCurve (γ s i T) (col s).1.k p.2   := by
  filter_upwards [eventually_all.2 hG, hκ, D.eventually_cyl C₀, D.eventually_iface_ne C₀ hr, eventually_all.2 (D.eventually_pieceIso C₀ hr)] with i h1 h2 h3 ha h6
  obtain ⟨κ, h2⟩ := h2
  choose θ t h7 h8 using h6
  obtain ⟨F, hF, hF'⟩ := exists_gluedIso D.hB D.placed (D.𝓕.agrees_parO (C₀.pp i)) D.hC (fun c => (D.𝓕' c).agrees_parO ((D.conv c).pp i)) h1 h3 ha (h0 i) (e i) θ h2 (γ := fun s T => γ s i T) (fun s T => hγ s i T) fun s T => τ s i T + D.base i
  refine ⟨F, fun c => ?_, hF'⟩
  obtain ⟨Φ, a1, a2, a3, a4⟩ := hF c
  refine ⟨Φ, ⟨a1, fun y hy hy' => a2 y hy hy'⟩, a3, t c, h7 c, fun ζ hζ => ?_⟩
  rw [a4]
  exact h8 c ζ hζ

set_option maxHeartbeats 800000 in
/-- **The maps of `α_i` on the glued surfaces over `B`.** The surface over `B` is the domain of `α_i`, and `a₂` is the height of `α_i` minus the height of its lowest level. -/
theorem exists_isRead (h0 : ∀ i, (α i).data.top = 0) (hr : ∀ i, C₀.r i = D.r i) (ha : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), ∀ p, (D.conv c).a i p = C₀.a i ((D.removal c).resNode p))
    (hG : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), DropGluing D.B (D.W c) 0 D.B.top D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) (D.C c) (D.𝓕' c).𝔅 (gluePar ((D.conv c).pp i).1) (D.str' c i) (D.ε c) D.Λ)
    (hκ : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ κ : S → CylEnd.Sp.S → (α i).dom.S, HasColumns (α i) col κ)
    {γ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → EmbeddedLoop E Q} (hγ : ∀ s i T, γ s i T ∈ (col s).1.reps) (τ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → ℝ) :
    ∃ (a₂ : ∀ i, (C₀.srf i).S → ℝ) (u₂ : ∀ i, (C₀.srf i).S → Q), D.IsRead C₀ γ τ a₂ u₂ ∧ ∀ᶠ i in (𝒰 : Filter ℕ), ∃ F : (C₀.srf i).Iso (α i).dom, ∀ ζ, a₂ i ζ = (α i).data.a (F.φ ζ) - D.base i ∧ u₂ i ζ = (α i).data.u (F.φ ζ) := by
  obtain ⟨a₂, u₂, h⟩ := exists_maps (a := fun i => (α i).data.a) (u := fun i => (α i).data.u) C₀.u' D.base (D.eventually_iso C₀ h0 hr hG hκ hγ τ)
  refine ⟨a₂, u₂, ⟨hr, ha, hG, fun c => ?_, fun s => ?_⟩, ?_⟩
  · filter_upwards [h] with i h
    obtain ⟨F, ⟨h1, -⟩, h2⟩ := h
    obtain ⟨Φ, h3, h4, t, h5, h6⟩ := h1 c
    refine ⟨Φ, h3, h4, t, h5, fun ζ hζ => ?_⟩
    obtain ⟨h7, h8⟩ := h6 ζ hζ
    exact ⟨add_right_cancel ((h2 _).1.symm.trans h7), (h2 _).2.symm.trans h8⟩
  · filter_upwards [h] with i h
    obtain ⟨F, ⟨-, h1⟩, h2⟩ := h
    obtain ⟨T, h3, h4, h5, h6⟩ := h1 s
    refine ⟨T, h3, h4, h5, fun j hj w p hp hw => ?_⟩
    obtain ⟨h7, h8⟩ := h6 j hj w p hp hw
    exact ⟨add_right_cancel ((h2 _).1.symm.trans (h7.trans (add_assoc _ _ _).symm)), (h2 _).2.symm.trans h8⟩
  · filter_upwards [h] with i h
    obtain ⟨F, -, h2⟩ := h
    exact ⟨F, fun ζ => ⟨eq_sub_of_add_eq (h2 ζ).1.symm, (h2 ζ).2.symm⟩⟩

end InterleaveData

end SFT
