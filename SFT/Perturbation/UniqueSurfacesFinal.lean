import SFT.Perturbation.UniqueSurfacesCompare
import SFT.Perturbation.UniqueSurfacesGiven
import SFT.Perturbation.UniqueSurfacesMaps
import SFT.Perturbation.UniqueSurfacesArea
import SFT.Perturbation.DecompositionAllPieces

/-!
# Uniqueness of the decompositions near the identity

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

Let `D`, `D'` be two exact decompositions of the buildings `α ≅ Ψ(x) ≅ α'`, with the normalized coordinates of the fields `d_b`, both near the identity, `x` near the centre and the length `L` large.

* `isExact_formDiscs`: `D` is exact for the coordinates `υ e^σ ζ exp G'_z(λ_b, ζ)`, `λ_b = l'_b(q_b)`.
* The decomposition of `exists_comparison` with these `λ`, of a fixed length `L₁`, agrees with `D` on the surfaces of the pieces (`JoinedFamily.exists_agree`), hence also for the maps on the cores (`exists_eqOn_uOf`). So `λ` solves the equation of the discs, and `λ = μ(x)`.
* **`eventually_uniqueEndsAt`**: `λ(D) = μ(x) = λ(D')`, hence `D` and `D'` agree, again by `exists_agree`.
* **`uniqueEndsNearId`**, **`uniqueNearId`**, **`collarUnique`**, **`coherentDiscsExist`**: the statements for all buildings. There is no hypothesis on the pieces, since the maps of the pieces exist for one full chart at every building (`exists_onePieceInput`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The free ends of a building isomorphic to a member of a chart are given by the free punctures of the chart. -/
theorem Building.Iso.exists_pr {X : ChartData δ} {q : X.Sp 0} {hq : q ∈ X.O} {β : Building H 3 (δ.δ 0).δ} (Ψ : Building.Iso β (X.glued q hq)) {x : β.dom.S} (hx : x ∈ β.data.neg ∪ β.data.pos) : ∃ z ∈ X.B.neg ∪ X.B.pos, X.pr q z = Ψ.φ.φ x := by
  have h := (Ψ.mem_free x).2 hx
  rw [SFT.Perturbation.free_glued] at h
  exact h

/-- **Exact decompositions with the normalized coordinates** are exact for the coordinates in their common form. -/
theorem Decomposition.IsExact.isExact_formDiscs {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ} {ρ : EndStraightening H} {L σ : ℝ} {d d' : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
    {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {Λ : p.floorPieces → Type} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {D : Decomposition ρ L d' β α} {G : ∀ b, (NodedSurface.sigma (Xb b).Y).S → Λ b × ℂ → ℂ} {l : ∀ b, Λ b}
    (hD : D.IsExact fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (d b) σ (q b) (hq b))) (h : ∀ b, ∀ z ∈ (Xb b).B.neg ∪ (Xb b).B.pos, normDiscs (Xb b) (d b) σ (q b) (hq b) ((Xb b).pr (q b) z) ⊆ formDiscs (Xb b) (G b) (l b) σ (q b) (hq b) ((Xb b).pr (q b) z)) :
    D.IsExact fun b => pullDiscs (Ψ b) (formDiscs (Xb b) (G b) (l b) σ (q b) (hq b)) :=
  hD.mono fun b x hx k hk => by
    obtain ⟨k', h1, h2⟩ := hk
    obtain ⟨z, hz, hz'⟩ := (Ψ b).exists_pr hx
    refine ⟨k', ?_, h2⟩
    have h3 := h b z hz
    rw [hz'] at h3
    exact h3 h1

variable [HasProperEmbedding E Q] [CompactSpace Q]

set_option maxHeartbeats 1600000 in
/-- **Uniqueness of the surfaces of the pieces, with the names of the ends**, for a chart `X` at `p` with families at the pieces of `p` for which the maps of the pieces exist. -/
theorem eventually_uniqueEndsAt {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {X : ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} (hX : X.IsFull) (hA : X.AreaNear) {A : p.floorPieces → CenterFam δ}
    {ΦA : ∀ b, Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem)} (hM : HasPieceMaps stdRho X A (famRel Φ ΦA)) {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b)
    {Xb : p.floorPieces → ChartData δ} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)} (hXb : ∀ b, (Xb b).IsFull) : ∀ᶠ σ : ℝ in atTop, UniqueEndsAt p db σ X Xb Φ Φb := by
  classical
  choose m K' 𝒰' l' G' a1 a2 a3 a4 a5 a6 a7 using fun b => exists_discForm (hd b) ((hd b).invariant _ _ ⟨Φb b⟩ (hV b))
  let l₀ : ∀ b, Fin (m b) → ℝ := fun b => l' b ((Xb b).𝓕.famPar (Xb b).center) (uOf (Xb b).center)
  let G₀ : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → (∀ b, Fin (m b) → ℝ) × ℂ → ℂ := fun e w => G' e.1 e.2 (w.1 e.1, w.2)
  have hG₀ : ∀ e ∈ chartEnds Xb, IsHolFam (G₀ e) l₀ := fun e he =>
    (a5 e.1 e.2 he).comp_par (π := fun w : ∀ b, Fin (m b) → ℝ => w e.1) rfl (Eventually.of_forall fun w => ((contDiff_pi.1 contDiff_id) e.1).contDiffAt)
  obtain ⟨D₀⟩ := exists_joinedDomain_pieces Φb
  obtain ⟨𝓙, -⟩ := exists_joinedFamily D₀ (V := fun _ => univ) fun _ => univ_mem
  let tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b) := fun b => (exists_pieceTransition (Xb b) (D₀.preimage_pts b) (𝓙.𝓕' b)).some
  have h0 : ∀ b y₀ y s, ((ΦA b).symm.trans (Φb b)).φ.φ ((A b).pr (A b).center y₀) = (Xb b).pr (Xb b).center y → famRel Φ ΦA b y₀ s → pieceRel Φ Φb b y s := fun b y₀ y s h hs => by
    have h1 : (Φb b).φ.symm.φ ((Xb b).pr (Xb b).center y) = (ΦA b).φ.symm.φ ((A b).pr (A b).center y₀) := by rw [← h]; exact (Φb b).φ.symm_φ_apply _
    change X.pr X.center s = Φ.φ.φ (p.pieceIncl b _)
    rw [h1]; exact hs
  filter_upwards [JoinedFamily.exists_agree (shapeOfRatioArea p) Φ hX hA hXb 𝓙 tr hG₀, exists_eqOn_uOf isStraightening_stdRho Φb hXb a1, exists_oneFloorTest isStraightening_stdRho Φ Φb hXb,
    exists_comparison stdRho X A Xb (fun b => (ΦA b).symm.trans (Φb b)) (isOpen_famRel Φ ΦA) h0 hM a1 a2 a3 a4 a5 a6, eventually_all.2 fun b => eventually_ratioDiscs (a5 b) fun z => a6 b z _]
    with σ ⟨ε, C₀, hC₀, U₁, hU₁, 𝒩, L₀, h1⟩ ⟨U₂, hU₂, h2⟩ ⟨U₃, hU₃, _, 𝒩₃, h2'⟩ ⟨μ, h3⟩ h4
  -- the fixed length
  obtain ⟨L₁, h5, hL₁⟩ := ((h3 (fun b => U₁ b ∩ U₂ b) (fun b => inter_mem (hU₁ b) (hU₂ b)) 𝒩).and (eventually_ge_atTop (max L₀ 1))).exists
  rw [nhds_prod_eq] at h5
  obtain ⟨Pl, hPl, Px, hPx, h5⟩ := eventually_prod_iff.1 h5
  -- the neighbourhood of the parameters
  have hT : {l : ∀ b, Fin (m b) → ℝ | l ∈ C₀ ∧ Pl l ∧ ∀ b, ∀ (q : (Xb b).Sp 0) (hq : q ∈ (Xb b).O), RatioDiscs (Xb b) σ q hq (formDiscs (Xb b) (G' b) (l b) σ q hq)} ∈ 𝓝 l₀ :=
    inter_mem hC₀ (inter_mem hPl (eventually_all.2 fun b => ((continuous_apply b).tendsto l₀).eventually (h4 b)))
  rw [nhds_pi] at hT
  obtain ⟨I, O, hO, hOT⟩ := Filter.mem_pi'.1 hT
  have hm : ∀ b, ∀ᶠ q in 𝓝 (Xb b).center, (((Xb b).𝓕.famPar q, uOf q) : ParOf (Xb b) × CoreMap (Xb b)) ∈ 𝒰' b := fun b => (a3 b).dom.isOpen (Change.isFam_uOf (Xb b) (a1 b) (Xb b).center_mem) (a4 b)
  have hl : ∀ b, Tendsto (fun q : (Xb b).Sp 0 => l' b ((Xb b).𝓕.famPar q) (uOf q)) (𝓝 (Xb b).center) (𝓝 (l₀ b)) := fun b =>
    ((a3 b).contDiffAt le_rfl (Change.isFam_uOf (Xb b) (a1 b) (Xb b).center_mem) (a4 b)).continuousAt
  refine ⟨fun b => ((U₁ b ∩ (U₂ b ∩ U₃ b)) ∩ {q | (((Xb b).𝓕.famPar q, uOf q) : ParOf (Xb b) × CoreMap (Xb b)) ∈ 𝒰' b}) ∩ {q | l' b ((Xb b).𝓕.famPar q) (uOf q) ∈ O b ∧ ∀ (hq : q ∈ (Xb b).O) (σ : ℝ), ∀ z ∈ (Xb b).B.neg ∪ (Xb b).B.pos, normDiscs (Xb b) (db b) σ q hq ((Xb b).pr q z) ⊆ formDiscs (Xb b) (G' b) (l' b ((Xb b).𝓕.famPar q) (uOf q)) σ q hq ((Xb b).pr q z)},
    fun b => inter_mem (inter_mem (inter_mem (hU₁ b) (inter_mem (hU₂ b) (hU₃ b))) (hm b)) (((hl b).eventually (hO b)).and (a7 b)), 𝒩.union 𝒩₃, ?_⟩
  filter_upwards [eventually_ge_atTop (max L₀ 1)] with L hL
  filter_upwards [h1 L ((le_max_left _ _).trans hL) L₁ ((le_max_left _ _).trans hL₁), h1 L ((le_max_left _ _).trans hL) L ((le_max_left _ _).trans hL), hPx, h2'] with x e1 e2 e3 e4 hx
  have hL0 : 0 < L := one_pos.trans_le ((le_max_right _ _).trans hL)
  have hL0' : 0 < L₁ := one_pos.trans_le ((le_max_right _ _).trans hL₁)
  -- the parameters of one decomposition
  have key : ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α),
      (∀ b, q b ∈ (U₁ b ∩ (U₂ b ∩ U₃ b)) ∩ {q | (((Xb b).𝓕.famPar q, uOf q) : ParOf (Xb b) × CoreMap (Xb b)) ∈ 𝒰' b}) → (fun b => l' b ((Xb b).𝓕.famPar (q b)) (uOf (q b))) ∈ C₀ ∧ Pl (fun b => l' b ((Xb b).𝓕.famPar (q b)) (uOf (q b))) ∧ (∀ b, ∀ (q₁ : (Xb b).Sp 0) (hq₁ : q₁ ∈ (Xb b).O), RatioDiscs (Xb b) σ q₁ hq₁ (formDiscs (Xb b) (G' b) (l' b ((Xb b).𝓕.famPar (q b)) (uOf (q b))) σ q₁ hq₁)) →
      D.IsExact (fun b => pullDiscs (Ψ b) (formDiscs (Xb b) (G' b) (l' b ((Xb b).𝓕.famPar (q b)) (uOf (q b))) σ (q b) (hq b))) → D.IsNearId Φ Φb (𝒩.union 𝒩₃) Ψ₀ Ψ → (fun b => l' b ((Xb b).𝓕.famPar (q b)) (uOf (q b))) = μ x := by
    intro α Ψ₀ q hq β Ψ D hU ⟨c1, c2, c3⟩ hE hI
    obtain ⟨d₂, q₂, hq₂, β₂, Ψ₂, D₂, b1, b2, b3, b4⟩ := h5 c2 e3 hx
    obtain ⟨υ, g1⟩ := D.exists_hasGerm (G := fun b z w => G₀ ⟨b, z⟩ w) (l := fun b => l' b ((Xb b).𝓕.famPar (q b)) (uOf (q b))) hE
    obtain ⟨υ', g2⟩ := D₂.exists_hasGerm (G := fun b z w => G₀ ⟨b, z⟩ w) (l := fun b => l' b ((Xb b).𝓕.famPar (q b)) (uOf (q b))) b2
    obtain ⟨Pl₁, Pl₂, F, ha⟩ := e1 hx _ c1 α Ψ₀ q hq β Ψ _ db D _ (.refl _) q₂ hq₂ β₂ Ψ₂ _ d₂ D₂ υ υ' (fun b => (hU b).1.1) (fun b => (b1 b).1) (fun b => c3 b _ _) (fun b => c3 b _ _) hE b2 hI.left b3 g1 g2
    have h6 := h2 L L₁ hL0 hL0' α _ _ q hq β Ψ db D _ q₂ hq₂ β₂ Ψ₂ d₂ D₂ _ F (fun b => (hU b).1.2.1) (fun b => (b1 b).2) (Decomposition.hasRatio hE fun b => c3 b _ _) (Decomposition.hasRatio b2 fun b => c3 b _ _) hE b2
      (e4 hx L hL0 α Ψ₀ q hq β Ψ db D _ (fun b => (hU b).1.2.2) (Decomposition.hasRatio hE fun b => c3 b _ _) hE hI.right) ha.rep ha.comp
    refine b4 fun b => ?_
    rw [← ha.par b]
    exact ((a3 b).eq_of_eqOn (hU b).2 (h6 b)).symm
  intro α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' hU hU' hE hE' hI hI'
  have k1 := hOT (fun b _ => (hU b).2.1)
  have k1' := hOT (fun b _ => (hU' b).2.1)
  have k2 := hE.isExact_formDiscs fun b => (hU b).2.2 (hq b) σ
  have k2' := hE'.isExact_formDiscs fun b => (hU' b).2.2 (hq' b) σ
  have k3 := (key α Ψ₀ q hq β Ψ D (fun b => (hU b).1) k1 k2 hI).trans (key α' Ψ₀' q' hq' β' Ψ' D' (fun b => (hU' b).1) k1' k2' hI').symm
  have k4 : D'.IsExact (fun b => pullDiscs (Ψ' b) (formDiscs (Xb b) (G' b) (l' b ((Xb b).𝓕.famPar (q b)) (uOf (q b))) σ (q' b) (hq' b))) := by
    have : ∀ b, l' b ((Xb b).𝓕.famPar (q b)) (uOf (q b)) = l' b ((Xb b).𝓕.famPar (q' b)) (uOf (q' b)) := congrFun k3
    simp only [this]; exact k2'
  obtain ⟨υ, g1⟩ := D.exists_hasGerm (G := fun b z w => G₀ ⟨b, z⟩ w) (l := fun b => l' b ((Xb b).𝓕.famPar (q b)) (uOf (q b))) k2
  obtain ⟨υ', g2⟩ := D'.exists_hasGerm (G := fun b z w => G₀ ⟨b, z⟩ w) (l := fun b => l' b ((Xb b).𝓕.famPar (q b)) (uOf (q b))) k4
  obtain ⟨Pl₁, Pl₂, F, ha⟩ := e2 hx _ k1.1 α Ψ₀ q hq β Ψ _ db D α' Ψ₀' q' hq' β' Ψ' _ db D' υ υ' (fun b => (hU b).1.1.1) (fun b => (hU' b).1.1.1) (fun b => k1.2.2 b _ _) (fun b => k1.2.2 b _ _) k2 k4 hI.left hI'.left g1 g2
  exact ⟨F, ha.surfaceIso k2 k4 hL0, fun e _ => ha.rep e.1 e.2, Pl₁.adapted, Pl₂.adapted⟩

/-- **The pieces of two exact decompositions near the identity are isomorphic, with the names of the ends**, for all buildings `p` and all fields of discs at the pieces. -/
theorem uniqueEndsNearId (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) : UniqueEndsNearId p db := by
  obtain ⟨X, Φ, 𝔛, ΦA, hX, h⟩ := exists_onePieceInput p
  have : Nonempty Q := nonempty_of_building p
  exact uniqueEndsNearId_of_chart Φ fun V hd hV Xb Φb hXb => eventually_uniqueEndsAt hX 𝔛.area (𝔛.hasPieceMaps fun b y _ => (h b y _).2 rfl) hd hV hXb

/-- **The pieces of two exact decompositions near the identity are isomorphic.** -/
theorem uniqueNearId (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) : UniqueNearId p db := (uniqueEndsNearId p db).uniqueNearId

/-- **The collar formula defines one functor near `p`.** -/
theorem collarUnique {K : Type} [DataKeys δ K] (R : CRRep δ) : CollarUnique K R := collarUnique_of_uniqueNearId fun p => uniqueNearId p

/-- **Coherent fields of discs exist.** -/
theorem coherentDiscsExist {K : Type} [PartKeys δ K] (R : CRRep δ) : CoherentDiscsExist K R := coherentDiscsExist_of_uniqueEnds fun p _ db _ _ _ => uniqueEndsNearId p db

end SFT
