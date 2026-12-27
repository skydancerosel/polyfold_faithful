import SFT.Building.DropCylinderExample
import SFT.Perturbation.SameShapeEnds
import SFT.Perturbation.DecompositionCoherent

/-!
# Two floors with an interface, without trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3, 12.3, 13 and 18; blueprint for the consistent perturbations, D1.3, D1.4.

* `twoFloors P γ`: two cylinders over a periodic orbit `P`, one above the other, each with one marked point, and a constant sphere with three marked points on each floor. By the marked points the cylinders are not trivial cylinders.
* **`isBuilding_twoFloors`**, `not_isTrivialCyl_twoFloors`, `isIface_twoFloors`: a stable building of height two without trivial cylinders, with exactly one interface pair, for every periodic orbit of every stable Hamiltonian structure.
* **`IsNearDec.mem_paired`**: if the pieces at both sides of an interface pair are not trivial cylinders, then in every decomposition with `IsNearDec` the ends at this pair are paired. So for `twoFloors` a decomposition with `IsNearDec` has a paired end.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SFT.NodedSurface

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q]

/-! ## 1. The building -/

section Data

variable {P : orbits H} {γ : EmbeddedLoop E Q} (q₀ : Q) (hγ : γ ∈ P.1.reps)

/-- The point `1` of the sphere. -/
private def ptOne : S2 := zetaS.symm 1

private theorem ptOne_ne_zero : ptOne ≠ zeroS := fun h => by
  have := congrArg zetaS h; rw [zetaS_zeroS, ptOne, zetaS_symm_apply] at this; exact one_ne_zero this

private theorem ptOne_ne_infty : ptOne ≠ inftyS := mem_zetaS_source.1 (zetaS.map_target (mem_univ (1 : ℂ)))

/-- One marked point on each of the two cylinders. -/
def twoFloorsMarks : Set (towerSurface 1).S := {x | ∃ i, x = cp i ptOne}

/-- **Two cylinders with a marked point, one above the other**, and a constant sphere with three marked points on each floor. -/
def twoFloors : BuildingData H (towerSurface 1) := (towerData q₀ 1 hγ).addMarks twoFloorsMarks

theorem disjoint_twoFloorsMarks : Disjoint twoFloorsMarks (towerData q₀ 1 hγ).special := by
  refine disjoint_left.2 ?_
  rintro _ ⟨i, rfl⟩ h
  rcases (tower_special P γ q₀ 1 _).1 h with h | ⟨j, r, -, h⟩
  · obtain ⟨j, h | h⟩ := (tower_punct P γ q₀ 1 _).1 h
    · exact ptOne_ne_zero (cp_inj.1 h).2
    · exact ptOne_ne_infty (cp_inj.1 h).2
  · exact cp_ne_dp h

/-- **This is a stable building.** -/
theorem isBuilding_twoFloors {k : ℕ} (hk : 3 ≤ k) (δ : OrbitsStar H → ℝ) : (twoFloors q₀ hγ).IsBuilding k δ :=
  (isBuilding_tower q₀ 1 hγ hk δ).addMarks ((finite_range fun i : Fin 2 => (cp i ptOne : (towerSurface 1).S)).subset fun _ ⟨i, h⟩ => ⟨i, h.symm⟩) (disjoint_twoFloorsMarks q₀ hγ)

/-- **No component is a trivial cylinder.** -/
theorem not_isTrivialCyl_twoFloors (x : (towerSurface 1).S) : ¬ (twoFloors q₀ hγ).IsTrivialCyl x := fun h => by
  obtain ⟨h1, h2⟩ := (BuildingData.isTrivialCyl_addMarks (disjoint_twoFloorsMarks q₀ hγ) _).1 h
  obtain ⟨i, p, rfl | rfl⟩ := tower_surj x
  · have hC : connectedComponent (α := (towerSurface 1).S) (cp i p) = range (cp i) := component_sp (I := TowerIndex 1) (i, false) p
    rw [hC] at h2
    exact disjoint_left.1 h2 ⟨i, rfl⟩ ⟨_, rfl⟩
  · exact not_isTrivialCyl_tower q₀ 1 hγ i p h1

/-- **There is exactly one interface pair.** -/
theorem isIface_twoFloors (z z' : (towerSurface 1).S) : (twoFloors q₀ hγ).IsIface z z' ↔ z = cp 0 zeroS ∧ z' = cp 1 inftyS := by
  refine (tower_iface P γ q₀ 1 z z').trans ⟨?_, fun h => ⟨0, h⟩⟩
  rintro ⟨i, h⟩
  obtain rfl := Subsingleton.elim i 0
  exact h

/-- The building over `H`. -/
def twoFloorsBuilding {k : ℕ} (hk : 3 ≤ k) (δ : OrbitsStar H → ℝ) : Building H k δ := ⟨towerSurface 1, twoFloors q₀ hγ, isBuilding_twoFloors q₀ hγ hk δ⟩

end Data

/-! ## 2. Paired ends -/

open SFT.Perturbation ChartData

variable [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {ρ : EndStraightening H} {L σ ε₀ : ℝ} {db : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {x : X.Sp 0} {hx : x ∈ X.O} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O}
  {D : Decomposition ρ L db β α} {Ψ₀ : Building.Iso α (X.glued x hx)} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)}

/-- **The ends at an interface pair of the building `p` are paired**, if the components at both sides are not trivial cylinders. -/
theorem IsNearDec.mem_paired (h : IsNearDec Φ Φb σ ε₀ D Ψ₀ Ψ N) {z z' : p.dom.S} (hz : p.data.IsIface z z') (h1 : ¬ p.data.IsTrivialCyl z) (h2 : ¬ p.data.IsTrivialCyl z') :
    ∃ e ∈ D.𝔓.A, D.𝔓.σ e ∈ D.𝔓.A ∧ D.𝔓.σ e ≠ e := by
  obtain ⟨w, rfl⟩ := (readIso Φ).φ.surjective z
  obtain ⟨w', rfl⟩ := (readIso Φ).φ.surjective z'
  have hw := ((readIso Φ).isIface_iff w w').1 hz
  obtain ⟨e, he⟩ := exists_place Φ Φb (z := w) (Or.inl (Or.inr ⟨_, hw⟩)) fun h => h1 ((Building.isTrivialCyl_iso (readIso Φ) w).2 h)
  obtain ⟨e', he'⟩ := exists_place Φ Φb (z := w') (Or.inr (Or.inr ⟨_, hw⟩)) fun h => h2 ((Building.isTrivialCyl_iso (readIso Φ) w').2 h)
  have hne : e ≠ e' := by
    rintro rfl
    have h3 := hw.2
    rw [← he, ← he'] at h3; omega
  have hA : endAt Ψ e ∈ D.𝔓.A := by_contra fun hA => h.not_joined hA e' ((joined_iff (Φ := Φ) e e').2 ⟨hne, by rw [he, he']; exact .single (Or.inl (Or.inl hw))⟩)
  exact ⟨_, hA, D.gluing.pairs.mem _ hA, D.gluing.pairs.ne _ hA⟩

/-! ## 3. One chart -/

variable [HasProperEmbedding E Q]

/-- **Decompositions with `IsNearDec` near the centre of one chart `X`**, from the maps of the pieces for this chart. This is `NearDecompositionId.exists_isNearDec` for one chart in place of all charts. -/
theorem exists_isNearDec_of_hasPieceMaps {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} (hA : X.AreaNear) (Φ : Building.Iso p (X.glued X.center X.center_mem)) {A : p.floorPieces → CenterFam δ} (ΦA : ∀ b, Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem))
    (hM : HasPieceMaps stdRho X A (famRel Φ ΦA)) {Xb : p.floorPieces → ChartData δ} (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b) :
    ∀ᶠ σ in atTop, ∃ ε₀ : ℝ, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ᶠ L in atTop, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
      ∃ (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β (X.glued x hx)),
        (∀ b, q b ∈ U b) ∧ IsNearDec Φ Φb σ ε₀ D (Building.Iso.refl _) Ψ (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) := by
  have hV' : ∀ b, (Xb b).glued (Xb b).center (Xb b).center_mem ∈ V b := fun b => (hd b).invariant _ _ ⟨Φb b⟩ (hV b)
  have hexp : ∀ c : ℝ, Tendsto (fun L : ℝ => Real.exp (-2 * Real.pi * (L + c))) atTop (𝓝 0) := fun c =>
    Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ c tendsto_id).const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
  have h0 : ∀ b y₀ y s, ((ΦA b).symm.trans (Φb b)).φ.φ ((A b).pr (A b).center y₀) = (Xb b).pr (Xb b).center y → famRel Φ ΦA b y₀ s → pieceRel Φ Φb b y s := fun b y₀ y s h hs => by
    have h1 : (Φb b).φ.symm.φ ((Xb b).pr (Xb b).center y) = (ΦA b).φ.symm.φ ((A b).pr (A b).center y₀) := by rw [← h]; exact (Φb b).φ.symm_φ_apply _
    change X.pr X.center s = Φ.φ.φ (p.pieceIncl b _)
    rw [h1]; exact hs
  filter_upwards [exists_coherentDecomposition stdRho X A Xb (fun b => (ΦA b).symm.trans (Φb b)) hd hV' (isOpen_famRel Φ ΦA) (R' := pieceRel Φ Φb) h0 hM, exists_nearCentre hA Φ Φb, eventually_all.2 fun b => eventually_isRatio (Xb b) (hd b) (hV' b), eventually_ge_atTop 0] with σ ⟨κ, h, _⟩ ⟨ε₀, h2⟩ h3 hσ
  obtain ⟨𝒩, hthin⟩ := exists_thin (ρ := stdRho) (Φ := Φ) (Φb := Φb) hσ
  refine ⟨ε₀, fun U hU => ?_⟩
  filter_upwards [h (fun b => U b ∩ {q | ∀ z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz q}) (fun b => inter_mem (hU b) (h3 b)) 𝒩, eventually_gt_atTop 0,
    (hexp 4).eventually_lt_const (show (0 : ℝ) < 1 / 25000 by norm_num), (hexp 1).eventually_lt_const (show (0 : ℝ) < 1 / 2000 by norm_num)] with L ⟨W, w1, w2, _, w3, _⟩ hL l2 l3
  filter_upwards [w1.mem_nhds w2, h2, hthin] with x hxW k1 k2 hx
  obtain ⟨hq, β, Ψ, a1, D, a2, a3⟩ := w3 x hxW hx
  exact ⟨_, hq, β, Ψ, D, fun b => (a1 b).1, ⟨k1 hx, hσ, hL, l2, l3, fun e _ hw => Decomposition.exists_ratio_end a2 (fun b => (a1 b).2) e hw, a2, k2 hx L _ (Building.Iso.refl _) _ hq β Ψ db D a3⟩⟩

/-- **A decomposition with `IsNearDec` and a paired end**, at a building `p` with an interface pair between components which are not trivial cylinders, from the maps of the pieces for one chart at `p`. The charts at the pieces and the fields of discs on them exist. -/
theorem exists_isNearDec_paired {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} (hA : X.AreaNear) (Φ : Building.Iso p (X.glued X.center X.center_mem)) {A : p.floorPieces → CenterFam δ} (ΦA : ∀ b, Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem))
    (hM : HasPieceMaps stdRho X A (famRel Φ ΦA)) {z z' : p.dom.S} (hz : p.data.IsIface z z') (h1 : ¬ p.data.IsTrivialCyl z) (h2 : ¬ p.data.IsTrivialCyl z') :
    ∃ (Xb : p.floorPieces → ChartData δ) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (db : p.floorPieces → DiscFam δ) (σ ε₀ L : ℝ), (∀ b, (Xb b).IsFull) ∧ (∀ b, IsDiscField (members (Xb b)) (db b)) ∧
      ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ∃ (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β (X.glued x hx)),
        IsNearDec Φ Φb σ ε₀ D (Building.Iso.refl _) Ψ (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) ∧ ∃ e ∈ D.𝔓.A, D.𝔓.σ e ∈ D.𝔓.A ∧ D.𝔓.σ e ≠ e := by
  have ex : ∀ b : p.floorPieces, ∃ (Y : ChartData δ) (_ : Building.Iso (p.piece b) (Y.glued Y.center Y.center_mem)) (d : DiscFam δ), Y.IsFull ∧ IsDiscField (members Y) d := fun b => by
    obtain ⟨Y, hY, ⟨g⟩, -, -⟩ := (p.piece b).exists_full_chartData_area δ
    obtain ⟨Φc, -⟩ := Y.exists_isoCenter
    obtain ⟨d, hd⟩ := exists_isDiscField_members hY
    exact ⟨Y, g.symm.trans Φc, d, hY, hd⟩
  choose Xb Φb db hXb hd using ex
  obtain ⟨σ, ε₀, h⟩ := (exists_isNearDec_of_hasPieceMaps hA Φ ΦA hM Φb hd fun b => (hd b).invariant _ _ ⟨(Φb b).symm⟩ (glued_mem_members (Xb b).center_mem)).exists
  obtain ⟨L, h⟩ := (h (fun _ => univ) fun _ => univ_mem).exists
  refine ⟨Xb, Φb, db, σ, ε₀, L, hXb, hd, h.mono fun x h hx => ?_⟩
  obtain ⟨q, hq, β, Ψ, D, -, hD⟩ := h hx
  exact ⟨q, hq, β, Ψ, D, hD, hD.mem_paired hz h1 h2⟩

end SFT
