import SFT.Perturbation.CoherentDiscsPropagate
import SFT.Perturbation.CoherentDiscsRefine
import SFT.Perturbation.CollarExistsFunctor
import SFT.Perturbation.InductionOneFloorCollar

/-!
# Fields of discs near `p` from the local forms in one chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4, D1.C5.

The decompositions of the members `Ψ(x)` of one chart at `p` give coordinates `e_x` at their free punctures. For a field of discs the `e_x` have to be compatible with the isomorphisms `Ψ(x) → Ψ(x₂)`.

* `HasLocalDiscs`, a statement: for large `σ`, `L` there are coordinates `e_x` which have the local form in the chart, are carried by a decomposition near the identity, and are the coordinates `w` on the trivial cylinders.
* `Decomposition.SurfaceIso.carriesDiscs_of`: `carriesDiscs` for the coordinates on two buildings, without a field of discs.
* **`exists_invariantOn`**: the `e_x` are compatible with all isomorphisms of the members near the centre. One decomposition of `Ψ(x)` with a larger scale and a larger depth is compared with the given ones at `x` and at `x₂`.
* `HasMemForm.eventually`: the local form near the centre is a local form near all points near the centre.
* **`exists_discField_of_invariantOn`**: compatible coordinates with the local form are a field of discs.
* **`hasDiscsNear_of_local`**: so `HasLocalDiscs` gives `HasDiscsNear`. **`coherentDiscsNear_of_local`**: this gives `CoherentDiscsNear`.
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

/-! ## 1. Pullbacks of coordinates -/

section Pull

variable {X Y : NodedSurface}

/-- The pullback under an isomorphism is injective. -/
theorem Perturbation.DiscAt.pull_injective (e : X.Iso Y) (x : X.S) : Injective (Perturbation.DiscAt.pull (x := x) e) := by
  intro d d' h
  obtain ⟨k, rfl⟩ := Quotient.exists_rep d
  obtain ⟨k', rfl⟩ := Quotient.exists_rep d'
  obtain ⟨c, hc, h1⟩ := Perturbation.DiscAt.mk_eq.1 (show Perturbation.DiscAt.mk (Perturbation.CoordAt.pull e k) = Perturbation.DiscAt.mk (Perturbation.CoordAt.pull e k') from h)
  refine Perturbation.DiscAt.mk_eq.2 ⟨c, hc, ?_⟩
  have h2 : Tendsto e.symm.φ (𝓝 (e.φ x)) (𝓝 x) := by
    have := e.symm.φ.continuous.tendsto (e.φ x)
    rwa [e.symm_φ_apply] at this
  filter_upwards [h2.eventually h1] with y hy
  have hy : k.1 (e.φ (e.symm.φ y)) = c * k'.1 (e.φ (e.symm.φ y)) := hy
  rwa [e.φ_symm_apply] at hy

end Pull

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- Coordinates at all points of the building `α`. -/
abbrev PtDiscs (α : Building H 3 (δ.δ 0).δ) : Type := ∀ ζ : α.dom.S, Perturbation.DiscAt α.dom ζ

open Classical in
/-- **The coordinates `e` on `α₁`, pulled back under `f : α → α₁`**, as a family with these values at `α`. The values at the other buildings are not used. -/
def moved {α α₁ : Building H 3 (δ.δ 0).δ} (f : Building.Iso α α₁) (e : PtDiscs α₁) : DiscFam δ := Function.update (fun _ _ => Perturbation.DiscAt.mk (Classical.arbitrary _)) α fun ζ => Perturbation.DiscAt.pull f.φ (e (f.φ.φ ζ))

theorem moved_self {α α₁ : Building H 3 (δ.δ 0).δ} (f : Building.Iso α α₁) (e : PtDiscs α₁) (ζ : α.dom.S) : moved f e α ζ = Perturbation.DiscAt.pull f.φ (e (f.φ.φ ζ)) := by
  classical
  unfold moved
  rw [Function.update_self]

theorem moved_refl {α : Building H 3 (δ.δ 0).δ} (e : PtDiscs α) (ζ : α.dom.S) : moved (Building.Iso.refl α) e α ζ = e ζ := by
  rw [moved_self]
  obtain ⟨h, h1⟩ := Quotient.exists_rep (e ζ)
  change Perturbation.DiscAt.pull (Building.Iso.refl α).φ (e ζ) = _
  rw [← h1]; rfl

/-- `e` is the coordinate `w` on the trivial cylinders of `α`. -/
def HasCylDiscAt [HasProperEmbedding E Q] [CompactSpace Q] (α : Building H 3 (δ.δ 0).δ) (e : PtDiscs α) : Prop := ∀ y ∈ α.data.neg ∪ α.data.pos, α.data.IsTrivialCyl y → IsCylDisc α y (e y)

/-- The coordinate `w` on the trivial cylinders is mapped to the coordinate `w`. -/
theorem HasCylDiscAt.pullback [HasProperEmbedding E Q] [CompactSpace Q] {α α₁ : Building H 3 (δ.δ 0).δ} (f : Building.Iso α α₁) {e : PtDiscs α₁} (h : HasCylDiscAt α₁ e) : HasCylDiscAt α (moved f e α) := fun y hy hc => by
  rw [moved_self]
  exact (h _ ((f.mem_free y).2 hy) ((Building.isTrivialCyl_iso f y).2 hc)).pull f

section Carries

variable {K : Type} {ρ : EndStraightening H} {L : ℝ} {d₁ : K → DiscFam δ} {β β' : K → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ}

/-- `CarriesDiscs` depends only on the coordinates at the free punctures of `α`. -/
theorem Decomposition.CarriesDiscs.congr_free [Finite K] {D : Decomposition ρ L d₁ β α} {d d' : DiscFam δ} (h : D.CarriesDiscs d) (he : ∀ ζ ∈ α.data.neg ∪ α.data.pos, d' α ζ = d α ζ) : D.CarriesDiscs d' := fun b ζ hζ hA hfree => by
  obtain ⟨k, k', h1, h2, h3⟩ := h b ζ hζ hA hfree
  exact ⟨k, k', h1, (he _ hfree).trans h2, h3⟩

open Decomposition in
/-- **The coordinates on two buildings**: if `Θ` carries the coordinates at the free punctures to those of `d` on `α`, and `Ξ : α → α'` maps the coordinates of `d` on `α` to those of `d'` on `α'`, then `Θ'` carries the coordinates to those of `d'`. -/
theorem Decomposition.SurfaceIso.carriesDiscs_of [Finite K] {D : Decomposition ρ L d₁ β α} {D' : Decomposition ρ L d₁ β' α'} {Ξ : Building.Iso α α'} {Φ : ∀ b, (β b).dom.Iso (β' b).dom} (T : D.SurfaceIso D' Ξ Φ) (hL : 0 < L)
    (hA : ∀ e ∈ freeEnds β, (⟨e.1, (Φ e.1).φ e.2⟩ : Σ b, (β' b).dom.S) ∉ D'.𝔓.A → e ∉ D.𝔓.A) {d d' : DiscFam δ} (hd : ∀ ζ ∈ α'.data.neg ∪ α'.data.pos, DiscAt.pull Ξ.symm.φ (d α (Ξ.symm.φ.φ ζ)) = d' α' ζ)
    (h : D.CarriesDiscs d) : D'.CarriesDiscs d' := by
  intro b ζ' hζ' hA' hΘ
  obtain ⟨ζ, rfl⟩ := (Φ b).φ.surjective ζ'
  have hζ : (⟨b, ζ⟩ : Σ b, (β b).dom.S) ∈ freeEnds β := T.mem_freeEnds.1 hζ'
  have h1 := hA _ hζ hA'
  obtain ⟨hφ, h2⟩ := D.isDisc _ hζ
  obtain ⟨hφ', h2'⟩ := D'.isDisc ⟨b, (Φ b).φ ζ⟩ hζ'
  have h3 : ∀ᶠ y in 𝓝 ζ, D'.Θ ⟨b, (Φ b).φ y⟩ = Ξ.φ.φ (D.Θ ⟨b, y⟩) := by
    have h4 : ∀ᶠ y in 𝓝 ζ, y ∈ (D.φ ⟨b, ζ⟩).source ∧ ‖D.φ ⟨b, ζ⟩ y‖ < 1 := ((D.φ ⟨b, ζ⟩).open_source.mem_nhds hφ.1 |> Filter.Eventually.and) (by
      filter_upwards [(tendsto_chart hφ).eventually (ball_mem_nhds (0 : ℂ) one_pos)] with y hy using mem_ball_zero_iff.1 hy)
    exact h4.mono fun y hy => T.eq_disc hL hζ h1 hA' (mem_endDiscs.2 hy)
  have e0 : D'.Θ ⟨b, (Φ b).φ ζ⟩ = Ξ.φ.φ (D.Θ ⟨b, ζ⟩) := h3.self_of_nhds
  have e1 : D.Θ ⟨b, ζ⟩ = Ξ.symm.φ.φ (D'.Θ ⟨b, (Φ b).φ ζ⟩) := by rw [e0]; exact (Ξ.φ.symm_φ_apply _).symm
  obtain ⟨h₀, h₀', c1, c2, c3⟩ := h b ζ hζ h1 (by rw [e1]; exact (Ξ.symm.mem_free _).2 hΘ)
  obtain ⟨c, hc, c4⟩ := DiscAt.mk_eq.1 (c1.symm.trans h2)
  obtain ⟨u, hu, hg⟩ := T.coord _ hζ
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  -- the coordinate on `α'`
  have key : ∀ x₀, ∀ h' : CoordAt α.dom x₀, d α x₀ = Perturbation.DiscAt.mk h' → x₀ = Ξ.symm.φ.φ (D'.Θ ⟨b, (Φ b).φ ζ⟩) → ∃ h'' : CoordAt α.dom (Ξ.symm.φ.φ (D'.Θ ⟨b, (Φ b).φ ζ⟩)), d α (Ξ.symm.φ.φ (D'.Θ ⟨b, (Φ b).φ ζ⟩)) = Perturbation.DiscAt.mk h'' ∧ h''.1 = h'.1 := by
    rintro _ h' h5 rfl; exact ⟨h', h5, rfl⟩
  obtain ⟨h₂, c5, c6⟩ := key _ h₀' c2 e1
  obtain ⟨h₁, c7, c8⟩ := Perturbation.CoordAt.exists_smul (CoordAt.pull Ξ.symm.φ h₂) (div_ne_zero hu0 hc)
  refine ⟨CoordAt.ofChart hφ', h₁, h2', ?_, ?_⟩
  · rw [c7, ← DiscAt.pull_mk, ← c5]
    exact (hd _ hΘ).symm
  · have t1 : Tendsto (Φ b).φ.symm (𝓝 ((Φ b).φ ζ)) (𝓝 ζ) := by
      have := (Φ b).φ.symm.continuous.tendsto ((Φ b).φ ζ)
      rwa [(Φ b).φ.symm_apply_apply] at this
    have t2 : Tendsto (fun y => D'.Θ ⟨b, y⟩) (𝓝 ((Φ b).φ ζ)) (𝓝 (D'.Θ ⟨b, (Φ b).φ ζ⟩)) :=
      let ⟨_, h, _⟩ := D'.hol b _ (D'.disc_dom hζ' hA' (mem_endDiscs.2 ⟨hφ'.1, (congrArg norm hφ'.2.1).trans_lt (by rw [norm_zero]; exact one_pos)⟩)); h.continuousAt
    filter_upwards [t2.eventually c8, t1.eventually (h3.and (c3.and (c4.and hg)))] with y a1 ⟨a2, a3, a4, a5⟩
    rw [(Φ b).φ.apply_symm_apply] at a2 a5
    rw [a1]
    change u / c * h₂.1 (Ξ.symm.φ.φ (D'.Θ ⟨b, y⟩)) = D'.φ ⟨b, (Φ b).φ ζ⟩ y
    have a6 : Ξ.symm.φ.φ (D'.Θ ⟨b, y⟩) = D.Θ ⟨b, (Φ b).φ.symm y⟩ := by rw [a2]; exact Ξ.φ.symm_φ_apply _
    have a4 : h₀.1 ((Φ b).φ.symm y) = c * D.φ ⟨b, ζ⟩ ((Φ b).φ.symm y) := a4
    have a5 : D'.φ ⟨b, (Φ b).φ ζ⟩ y = u * D.φ ⟨b, ζ⟩ ((Φ b).φ.symm y) := a5
    rw [a6, c6, a3, a4, a5]
    field_simp

end Carries

variable [HasProperEmbedding E Q] [CompactSpace Q]

/-! ## 2. Decompositions near the identity -/

section Near

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))
  (db : p.floorPieces → DiscFam δ)

/-- **An exact decomposition near the identity** of a building isomorphic to the member `Ψ(x)`. -/
structure NearDec (σ : ℝ) (U : ∀ b, Set ((Xb b).Sp 0)) (𝒩 : PieceTest Φ Φb) (L : ℝ) (x : X.Sp 0) (hx : x ∈ X.O) where
  α : Building H 3 (δ.δ 0).δ
  Ψ₀ : Building.Iso α (X.glued x hx)
  q : ∀ b, (Xb b).Sp 0
  hq : ∀ b, q b ∈ (Xb b).O
  β : p.floorPieces → Building H 3 (δ.δ 0).δ
  Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))
  D : Decomposition stdRho L db β α
  mem : ∀ b, q b ∈ U b
  exact : D.IsExact fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))
  near : D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ

/-- The uniqueness of the surfaces of the pieces at `x`, for one scale and one depth, as in `UniqueEndsNearId`. -/
def UniqueAt (σ : ℝ) (U : ∀ b, Set ((Xb b).Sp 0)) (𝒩 : PieceTest Φ Φb) (L : ℝ) (x : X.Sp 0) : Prop := ∀ hx : x ∈ X.O, ∀ G G' : NearDec Φ Φb db σ U 𝒩 L x hx,
  ∃ F : ∀ b, (G.β b).dom.Iso (G'.β b).dom, G.D.SurfaceIso G'.D (G.Ψ₀.trans G'.Ψ₀.symm) F ∧ (∀ e ∈ chartEnds Xb, (F e.1).φ (pieceAt G.Ψ e.1 e.2).2 = (pieceAt G'.Ψ e.1 e.2).2) ∧ G.D.IsAdapted Φb G.Ψ ∧ G'.D.IsAdapted Φb G'.Ψ

/-- Decompositions for other charts at the pieces, a larger scale and a larger depth give decompositions for `σ`, `U`, `𝒩`, `L`, which carry the same coordinates. -/
def RefineAt (σ : ℝ) (U : ∀ b, Set ((Xb b).Sp 0)) (𝒩 : PieceTest Φ Φb) (L : ℝ) : Prop :=
  ∀ (Xb' : p.floorPieces → ChartData δ) (Φb' : ∀ b, Building.Iso (p.piece b) ((Xb' b).glued (Xb' b).center (Xb' b).center_mem)), ∀ᶠ σ' in atTop,
    ∃ U' : ∀ b, Set ((Xb' b).Sp 0), (∀ b, U' b ∈ 𝓝 (Xb' b).center) ∧ ∃ 𝒩' : PieceTest Φ Φb', ∀ᶠ L' in atTop, ∀ (x : X.Sp 0) (hx : x ∈ X.O) (G' : NearDec Φ Φb' db σ' U' 𝒩' L' x hx),
      ∃ G : NearDec Φ Φb db σ U 𝒩 L x hx, ∀ e : PtDiscs (X.glued x hx), G.D.CarriesDiscs (moved G.Ψ₀ e) ↔ G'.D.CarriesDiscs (moved G'.Ψ₀ e)

variable {Φ Φb db}

/-- **Two decompositions at the same `x`** carry the same coordinates of `Ψ(x)`. -/
theorem NearDec.carries {σ : ℝ} {U : ∀ b, Set ((Xb b).Sp 0)} {𝒩 : PieceTest Φ Φb} {L : ℝ} {x : X.Sp 0} (hL : 0 < L) (hU : UniqueAt Φ Φb db σ U 𝒩 L x) {hx : x ∈ X.O} (G G' : NearDec Φ Φb db σ U 𝒩 L x hx) {e₀ : PtDiscs (X.glued x hx)} (h : G.D.CarriesDiscs (moved G.Ψ₀ e₀)) :
    G'.D.CarriesDiscs (moved G'.Ψ₀ e₀) := by
  obtain ⟨F, T, g1, g2, g3⟩ := hU hx G G'
  refine T.carriesDiscs_of hL (fun e he h => ?_) (fun ζ _ => ?_) h
  · obtain ⟨⟨⟨b, z⟩, hz⟩, rfl⟩ := exists_endAt G.Ψ he
    intro h'
    have h3 := g1 ⟨b, z⟩ hz
    refine h ?_
    change (⟨b, (F b).φ (pieceAt G.Ψ b z).2⟩ : Σ b, (G'.β b).dom.S) ∈ G'.D.𝔓.A
    rw [show (F b).φ (pieceAt G.Ψ b z).2 = (pieceAt G'.Ψ b z).2 from h3]
    exact (g3.mem ⟨b, z⟩ hz).2 ((g2.mem ⟨b, z⟩ hz).1 h')
  · rw [moved_self, moved_self]
    exact (DiscAt.pull_trans _ _ _).trans (DiscAt.pull_congr (fun y => G.Ψ₀.φ.φ_symm_apply _) e₀)

/-- `RefineAt` from `exists_refined_discs`. -/
theorem eventually_refineAt [∀ c, (p.piece c).Partition] (hw : ∀ c, (p.piece c).IsWhole) {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hdb : ∀ b, IsDiscField (V b) (db b)) (hVb : ∀ b, p.piece b ∈ V b) (hXb : ∀ b, (Xb b).IsFull) {Λb : p.floorPieces → FormSpace δ → ℚ≥0}
    (hN : ∀ c, NearGood (p.piece c) (fun _ => db c) (fun _ => Λb c) (Λb c) (db c)) :
    ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, RefineAt Φ Φb db σ U 𝒩 L := by
  filter_upwards [exists_refined_discs Φ Φb hw hdb hVb hXb hN] with σ h1 U hU 𝒩
  filter_upwards [h1 U hU 𝒩] with L h2 Xb' Φb'
  filter_upwards [h2 Xb' Φb'] with σ' ⟨U', hU', 𝒩', h3⟩
  refine ⟨U', hU', 𝒩', ?_⟩
  filter_upwards [h3] with L' h4 x hx G'
  obtain ⟨q, hq, β, Ψ, D, a1, a2, a3, a4⟩ := h4 x hx G'.α G'.Ψ₀ G'.q G'.hq G'.β G'.Ψ G'.D G'.mem G'.exact G'.near
  exact ⟨⟨G'.α, G'.Ψ₀, q, hq, β, Ψ, D, a1, a2, a3⟩, fun d => a4 _⟩

variable (Φ Φb) in
/-- **An automorphism `h` of `p` renames the pieces**: `exists_renamed` for the fields of discs. -/
theorem exists_renamed_discs [p.InvariantParts] (hs : ∀ (h : Building.Iso p p) (b b' : p.floorPieces) (g : Building.Iso (p.piece b) (p.piece b')), (∀ y, p.pieceIncl b' (g.φ.φ y) = h.φ.φ (p.pieceIncl b y)) → db b = db b') (h : Building.Iso p p) :
    ∃ (Xb' : p.floorPieces → ChartData δ) (Φb' : ∀ b, Building.Iso (p.piece b) ((Xb' b).glued (Xb' b).center (Xb' b).center_mem)), ∀ (σ : ℝ) (U' : ∀ b, Set ((Xb' b).Sp 0)), (∀ b, U' b ∈ 𝓝 (Xb' b).center) → ∀ 𝒩' : PieceTest Φ Φb',
      ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest (h.trans Φ) Φb, ∀ {L : ℝ} {x : X.Sp 0} {hx : x ∈ X.O} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition stdRho L db β α) (Ψ₀ : Building.Iso α (X.glued x hx))
        (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), (∀ b, q b ∈ U b) → D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D.IsNearId (h.trans Φ) Φb 𝒩 Ψ₀ Ψ →
          ∃ (q' : ∀ b, (Xb' b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb' b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb' b).glued (q' b) (hq' b))) (D' : Decomposition stdRho L db β' α), (∀ b, q' b ∈ U' b) ∧
            D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb' b) (db b) σ (q' b) (hq' b))) ∧ D'.IsNearId Φ Φb' 𝒩' Ψ₀ Ψ' ∧ ∀ d : DiscFam δ, D'.CarriesDiscs d ↔ D.CarriesDiscs d := by
  classical
  obtain ⟨κ, hκ, hg⟩ := Building.exists_partsEquiv h (Building.InvariantParts.carries h)
  choose g hg using hg
  let ε : p.floorPieces ≃ p.floorPieces := (Equiv.ofBijective κ hκ).symm
  have hε : ∀ b, κ (ε b) = b := fun b => (Equiv.ofBijective κ hκ).apply_symm_apply b
  -- the isomorphisms `ε(b) ≅ b`
  have hg' : ∀ b, ∃ f : Building.Iso (p.piece (ε b)) (p.piece b), ∀ y, p.pieceIncl b (f.φ.φ y) = h.φ.φ (p.pieceIncl (ε b) y) := fun b => by
    have h1 := hg (ε b)
    generalize g (ε b) = f at h1
    revert f
    rw [hε b]
    exact fun f h1 => ⟨f, h1⟩
  choose f hf using hg'
  have hd : (fun b => db (ε b)) = db := funext fun b => hs h _ _ (f b) (hf b)
  refine ⟨fun b => Xb (ε b), fun b => (f b).symm.trans (Φb (ε b)), fun σ U' hU' 𝒩' => ?_⟩
  -- the names
  have key : ∀ b y, h.φ.φ (ptAt Φb (ε b) y) = ptAt (Xb := fun b => Xb (ε b)) (fun b => (f b).symm.trans (Φb (ε b))) b y := fun b y => (hf b _).symm
  have h0 : ∀ {P : p.floorPieces → Type} (u : ∀ b, P (ε b)), ∃ u' : ∀ c, P c, ∀ b, u' (ε b) = u b := fun {P} u => ⟨(Equiv.piCongrLeft P ε) u, fun b => Equiv.piCongrLeft_apply_apply P ε u b⟩
  obtain ⟨U, hU⟩ := h0 (P := fun c => Set ((Xb c).Sp 0)) U'
  let P : p.floorPieces → Type := fun c => {t : Σ m : ℕ, (Fin m → Set (NodedSurface.sigma (Xb c).Y).S) × (Fin m → Set (NodedSurface.sigma X.Y).S) //
    (∀ i, IsCompact (t.2.1 i)) ∧ (∀ i, ∀ y ∈ t.2.1 i, y ∉ (Xb c).B.punct ∪ (NodedSurface.sigma (Xb c).Y).nodalPts) ∧ (∀ i, IsOpen (t.2.2 i)) ∧ ∀ i, ∀ y ∈ t.2.1 i, ∀ s, pieceRel (h.trans Φ) Φb c y s → s ∈ t.2.2 i}
  obtain ⟨t, ht⟩ := h0 (P := P) fun b => ⟨⟨𝒩'.m b, 𝒩'.C b, 𝒩'.V b⟩, 𝒩'.compact b, 𝒩'.off b, 𝒩'.isOpen b, fun i y hy s hs => 𝒩'.mem b i y hy s (hs.trans (congrArg Φ.φ.φ (key b y)))⟩
  refine ⟨U, fun c => ?_, ⟨fun c => (t c).1.1, fun c => (t c).1.2.1, fun c => (t c).1.2.2, fun c => (t c).2.1, fun c => (t c).2.2.1, fun c => (t c).2.2.2.1, fun c => (t c).2.2.2.2⟩, ?_⟩
  · obtain ⟨b, rfl⟩ := ε.surjective c
    rw [hU b]; exact hU' b
  intro L x hx β α D Ψ₀ q hq Ψ hq1 hD hN
  have hN' : ∀ b (i : Fin (𝒩'.m b)), ∀ y ∈ 𝒩'.C b i, ∃ s ∈ 𝒩'.V b i, Ψ₀.φ.φ (D.Θ ⟨ε b, (Ψ (ε b)).φ.symm.φ ((Xb (ε b)).pr (q (ε b)) y)⟩) = X.pr x s := fun b => by
    have h1 : ∀ i : Fin (t (ε b)).1.1, ∀ y ∈ (t (ε b)).1.2.1 i, ∃ s ∈ (t (ε b)).1.2.2 i, Ψ₀.φ.φ (D.Θ ⟨ε b, (Ψ (ε b)).φ.symm.φ ((Xb (ε b)).pr (q (ε b)) y)⟩) = X.pr x s := hN (ε b)
    rw [ht b] at h1
    exact h1
  have aux : ∀ d' : p.floorPieces → DiscFam δ, (fun b => db (ε b)) = d' → ∃ D' : Decomposition stdRho L d' (fun b => β (ε b)) α,
      D'.IsExact (fun b => pullDiscs (Ψ (ε b)) (normDiscs (Xb (ε b)) (d' b) σ (q (ε b)) (hq (ε b)))) ∧ (∀ b (i : Fin (𝒩'.m b)), ∀ y ∈ 𝒩'.C b i, ∃ s ∈ 𝒩'.V b i, Ψ₀.φ.φ (D'.Θ ⟨b, (Ψ (ε b)).φ.symm.φ ((Xb (ε b)).pr (q (ε b)) y)⟩) = X.pr x s) ∧
      ∀ d : DiscFam δ, D'.CarriesDiscs d ↔ D.CarriesDiscs d := by
    rintro _ rfl
    refine ⟨D.reindex ε, D.reindex_isExact ε hD, hN', fun d => ⟨fun h k => ?_, Decomposition.reindex_carriesDiscs ε⟩⟩
    obtain ⟨b, rfl⟩ := ε.surjective k
    exact h b
  obtain ⟨D', a1, a2, a3⟩ := aux _ hd
  exact ⟨fun b => q (ε b), fun b => hq (ε b), fun b => β (ε b), fun b => Ψ (ε b), D', fun b => hU b ▸ hq1 (ε b), a1, a2, a3⟩

/-- **The two members of an isomorphism.** A decomposition of `Ψ(x)` for the same charts, a large scale and a large depth gives a decomposition of `Ψ(x₂)`, `x₂ = g ∗ x`, for `σ`, `U`, `𝒩`, `L`, which carries the coordinates pulled back under the isomorphism. -/
theorem RefineAt.aut [p.InvariantParts] {σ : ℝ} {U : ∀ b, Set ((Xb b).Sp 0)} {𝒩 : PieceTest Φ Φb} {L : ℝ} (hR : RefineAt Φ Φb db σ U 𝒩 L) (hs : ∀ (h : Building.Iso p p) (b b' : p.floorPieces) (g : Building.Iso (p.piece b) (p.piece b')), (∀ y, p.pieceIncl b' (g.φ.φ y) = h.φ.φ (p.pieceIncl b y)) → db b = db b') (g : X.Aut) : ∀ᶠ σ' in atTop,
    ∃ U' : ∀ b, Set ((Xb b).Sp 0), (∀ b, U' b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩' : PieceTest Φ Φb, ∀ᶠ L' in atTop, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (x₂ : X.Sp 0) (hx₂ : x₂ ∈ X.O) (F : Building.Iso (X.glued x hx) (X.glued x₂ hx₂)),
      (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), F.φ.φ (X.pr x y) = X.pr x₂ (g.φ.φ y)) → ∀ G' : NearDec Φ Φb db σ' U' 𝒩' L' x hx, ∃ G : NearDec Φ Φb db σ U 𝒩 L x₂ hx₂, ∀ e : PtDiscs (X.glued x₂ hx₂), G.D.CarriesDiscs (moved G.Ψ₀ e) ↔ G'.D.CarriesDiscs (moved (G'.Ψ₀.trans F) e) := by
  obtain ⟨F₀, hF₀⟩ := exists_centerAut g
  obtain ⟨Xb', Φb', hN⟩ := exists_renamed_discs (Xb := Xb) Φ Φb hs ((Φ.trans F₀).trans Φ.symm)
  have hh : ((Φ.trans F₀).trans Φ.symm).trans Φ = Φ.trans F₀ := Building.Iso.ext (by ext x; exact Φ.φ.φ_symm_apply _)
  rw [hh] at hN
  filter_upwards [hR Xb' Φb'] with σ' ⟨U₁, u1, 𝒩₁, h1⟩
  obtain ⟨U', u2, 𝒩₂, h2⟩ := hN σ' U₁ u1 𝒩₁
  obtain ⟨𝒩', h3⟩ := exists_autTest (db := db) Φ Φb g hF₀ 𝒩₂
  refine ⟨U', u2, 𝒩', ?_⟩
  filter_upwards [h1] with L' h1
  filter_upwards [h3] with x h3 hx x₂ hx₂ F hF G'
  obtain ⟨q₁, hq₁, β₁, Ψ₁, D₁, c1, c2, c3, c4⟩ := h2 G'.D (G'.Ψ₀.trans F) G'.q G'.hq G'.Ψ G'.mem G'.exact (h3 hx x₂ hx₂ F hF G'.D G'.Ψ₀ G'.Ψ G'.near)
  obtain ⟨G, hG⟩ := h1 x₂ hx₂ ⟨G'.α, G'.Ψ₀.trans F, q₁, hq₁, β₁, Ψ₁, D₁, c1, c2, c3⟩
  exact ⟨G, fun d => (hG d).trans (c4 _)⟩

/-! ## 3. The compatibility with isomorphisms -/

/-- **Coordinates on the members of a chart.** They are indexed by the parameter `x`, since it is not claimed that different parameters give different buildings. -/
abbrev MemDiscs (X : ChartData δ) : Type := ∀ (x : X.Sp 0) (hx : x ∈ X.O), PtDiscs (X.glued x hx)

/-- The coordinates `e` at the free punctures of the members `Ψ(x)`, `x ∈ W`, are compatible with the isomorphisms of these members. -/
def InvariantOn (X : ChartData δ) (W : Set (X.Sp 0)) (e : MemDiscs X) : Prop :=
  ∀ x ∈ W, ∀ x₂ ∈ W, ∀ (hx : x ∈ X.O) (hx₂ : x₂ ∈ X.O) (F : Building.Iso (X.glued x hx) (X.glued x₂ hx₂)), ∀ ζ ∈ (X.glued x hx).data.neg ∪ (X.glued x hx).data.pos, DiscAt.pull F.φ (e x₂ hx₂ (F.φ.φ ζ)) = e x hx ζ

/-- **Coordinates which are carried by decompositions near the identity are compatible with the isomorphisms** of the members near the centre. The hypotheses are those for one scale and one depth; decompositions exist for all large scales and depths. -/
theorem exists_invariantOn [p.InvariantParts] (hE : NearDecompositionId stdRho p db fun _ => True) (hs : ∀ (h : Building.Iso p p) (b b' : p.floorPieces) (g : Building.Iso (p.piece b) (p.piece b')), (∀ y, p.pieceIncl b' (g.φ.φ y) = h.φ.φ (p.pieceIncl b y)) → db b = db b') (hX : X.IsFull) (hXb : ∀ b, (Xb b).IsFull) {σ : ℝ} {U : ∀ b, Set ((Xb b).Sp 0)} {𝒩 : PieceTest Φ Φb} {L : ℝ} (hL : 0 < L)
    (hU : ∀ᶠ x in 𝓝 X.center, UniqueAt Φ Φb db σ U 𝒩 L x) (hR : RefineAt Φ Φb db σ U 𝒩 L) {e : MemDiscs X}
    (hd : ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, (∃ G : NearDec Φ Φb db σ U 𝒩 L x hx, G.D.CarriesDiscs (moved G.Ψ₀ (e x hx))) ∧ HasCylDiscAt (X.glued x hx) (e x hx)) :
    ∃ W ∈ 𝓝 X.center, InvariantOn X W e := by
  classical
  have := Fintype.ofFinite X.Aut
  obtain ⟨σ', h1, ⟨U₀, u0, 𝒩₀, h2⟩, h3⟩ := ((eventually_all.2 fun g : X.Aut => hR.aut hs g).and ((hR Xb Φb).and (hE X Xb Φ Φb hX hXb))).exists
  choose U' u1 𝒩' h1 using h1
  -- one test for all automorphisms
  have hT : ∀ s : Finset X.Aut, ∃ 𝒩₁ : PieceTest Φ Φb, ∀ g ∈ s, ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition stdRho L db β α) {x : X.Sp 0} {hx : x ∈ X.O} (Ψ₀ : Building.Iso α (X.glued x hx)) {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O}
      (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), D.IsNearId Φ Φb 𝒩₁ Ψ₀ Ψ → D.IsNearId Φ Φb (𝒩' g) Ψ₀ Ψ := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨NearTest.empty _ _ _ _, fun g hg => absurd hg (Finset.notMem_empty g)⟩
    | insert g s _ ih =>
      obtain ⟨𝒩₁, h⟩ := ih
      refine ⟨(𝒩' g).union 𝒩₁, fun g' hg' L β α D x hx Ψ₀ q hq Ψ hD => ?_⟩
      rcases Finset.mem_insert.1 hg' with rfl | h'
      · exact hD.left
      · exact h g' h' D Ψ₀ Ψ hD.right
  obtain ⟨𝒩₁, h𝒩₁⟩ := hT Finset.univ
  obtain ⟨L', h4, h5, h6⟩ := ((eventually_all.2 h1).and (h2.and (h3 (fun b => (⋂ g, U' g b) ∩ U₀ b) (fun b => inter_mem ((iInter_mem).2 fun g => u1 g b) (u0 b)) (𝒩₁.union 𝒩₀)))).exists
  refine ⟨_, (eventually_all.2 h4).and (h6.and (hU.and hd)), ?_⟩
  rintro x ⟨k1, k2, k3, k4⟩ x₂ ⟨-, -, l3, l4⟩ hx hx₂ F ζ hζ
  obtain ⟨α, Ψ₀, q, hq, β, Ψ, b1, D, b2, b3, -⟩ := k2 hx
  obtain ⟨g, -, hg⟩ := hX x x₂ hx hx₂ F
  -- the decomposition of `Ψ(x)` with the large scale, for `σ`, `L` at `x` and at `x₂`
  obtain ⟨G₁, c1⟩ := h5 x hx ⟨α, Ψ₀, q, hq, β, Ψ, D, fun b => (b1 b).2, b2, b3.right⟩
  obtain ⟨G₂, c2⟩ := k1 g hx x₂ hx₂ F hg ⟨α, Ψ₀, q, hq, β, Ψ, D, fun b => mem_iInter.1 (b1 b).1 g, b2, h𝒩₁ g (Finset.mem_univ g) D Ψ₀ Ψ b3.left⟩
  obtain ⟨⟨A, hA⟩, cA⟩ := k4 hx
  obtain ⟨⟨B, hB⟩, cB⟩ := l4 hx₂
  have e1 : D.CarriesDiscs (moved Ψ₀ (e x hx)) := (c1 _).1 (NearDec.carries hL k3 A G₁ hA)
  have e2 : D.CarriesDiscs (moved (Ψ₀.trans F) (e x₂ hx₂)) := (c2 _).1 (NearDec.carries hL l3 B G₂ hB)
  have e3 := b2.eq_of_carriesDiscs e1 e2 (cA.pullback Ψ₀) (cB.pullback (Ψ₀.trans F))
  obtain ⟨η, rfl⟩ := Ψ₀.φ.φ.surjective ζ
  have e4 := e3 η ((Ψ₀.mem_free η).1 hζ)
  rw [moved_self, moved_self] at e4
  exact (DiscAt.pull_injective Ψ₀.φ η (e4.trans (DiscAt.pull_trans Ψ₀.φ F.φ _).symm)).symm

end Near

/-! ## 4. The field of discs -/

/-- **The local form of coordinates on the members of a chart** near `p₀`, as in `HasDiscForm`. -/
def HasMemForm (X : ChartData δ) (p₀ : X.Sp 0) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) (e : MemDiscs X) : Prop :=
  ∃ (m : ℕ) (K : Set (NodedSurface.sigma X.Y).S) (𝒰 : Set (ParOf X × CoreMap X)) (l : ParOf X → CoreMap X → (Fin m → ℝ)) (G : (Fin m → ℝ) × ℂ → ℂ), Core X K ∧ Visible X K p₀ ∧ LevelSmoothOn K 𝒰 l ∧
    (X.𝓕.famPar p₀, uOf p₀) ∈ 𝒰 ∧ IsHolFam G (l (X.𝓕.famPar p₀) (uOf p₀)) ∧
    ∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, Reads X p hz (e p hp) fun ζ => ζ * Complex.exp (G (l (X.𝓕.famPar p) (uOf p), ζ))

/-- **The local form near the centre is a local form near all points near the centre.** -/
theorem HasMemForm.eventually {X : ChartData δ} {z : (NodedSurface.sigma X.Y).S} {hz : z ∈ X.B.neg ∪ X.B.pos} {e : MemDiscs X} (h : HasMemForm X X.center hz e) : ∀ᶠ p₀ in 𝓝 X.center, HasMemForm X p₀ hz e := by
  obtain ⟨m, K, 𝒰, l, G, a1, a2, a3, a4, a5, a6⟩ := h
  have hf := Change.isFam_uOf X a1 X.center_mem
  have t : ContinuousAt (fun p : X.Sp 0 => l (X.𝓕.famPar p) (uOf p)) X.center := (a3.contDiffAt le_rfl hf a4).continuousAt
  have b1 : ∀ᶠ w in 𝓝 (l (X.𝓕.famPar X.center) (uOf X.center)), IsHolFam G w := by
    have hc : Tendsto (fun w : Fin m → ℝ => (w, (0 : ℂ))) (𝓝 (l (X.𝓕.famPar X.center) (uOf X.center))) (𝓝 (l (X.𝓕.famPar X.center) (uOf X.center), 0)) := (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [hc.eventually (eventually_eventually_nhds.2 a5.smooth), hc.eventually (eventually_eventually_nhds.2 a5.holo)] with w h1 h2 using ⟨h1, h2⟩
  filter_upwards [eventually_eventually_nhds.2 a2, a3.dom.isOpen hf a4, t.eventually b1, eventually_eventually_nhds.2 a6] with p₀ c1 c2 c3 c4
  exact ⟨m, K, 𝒰, l, G, a1, c1, a3, c2, c3, c4⟩

/-- A family of discs which agrees with `e` near `p₀` at the free punctures has the local form. -/
theorem HasMemForm.hasDiscForm {X : ChartData δ} {p₀ : X.Sp 0} {z : (NodedSurface.sigma X.Y).S} {hz : z ∈ X.B.neg ∪ X.B.pos} {e : MemDiscs X} (h : HasMemForm X p₀ hz e) {d : DiscFam δ}
    (hd : ∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, ∀ ζ ∈ (X.glued p hp).data.neg ∪ (X.glued p hp).data.pos, d (X.glued p hp) ζ = e p hp ζ) : HasDiscForm X p₀ hz d := by
  obtain ⟨m, K, 𝒰, l, G, a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨m, K, 𝒰, l, G, a1, a2, a3, a4, a5, ?_⟩
  filter_upwards [a6, hd] with p b1 b2 hp
  obtain ⟨k, k1, k2⟩ := b1 hp
  exact ⟨k, (b2 hp _ (by rw [free_glued]; exact mem_image_of_mem _ hz)).trans k1, k2⟩

/-- **Compatible coordinates with the local form are a field of discs** near the centre. -/
theorem exists_discField_of_invariantOn {X : ChartData δ} {e : MemDiscs X} {W₀ : Set (X.Sp 0)} (hW₀ : W₀ ∈ 𝓝 X.center) (hinv : InvariantOn X W₀ e) (hform : ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), HasMemForm X X.center hz e) :
    ∃ (W : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), IsDiscField W d ∧ ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, X.glued x hx ∈ W ∧ ∀ ζ ∈ (X.glued x hx).data.neg ∪ (X.glued x hx).data.pos, d (X.glued x hx) ζ = e x hx ζ := by
  classical
  have hfin : Finite (X.B.neg ∪ X.B.pos : Set (NodedSurface.sigma X.Y).S) := (X.hB.finite_neg.union X.hB.finite_pos).to_subtype
  have h0 : ∀ᶠ x in 𝓝 X.center, x ∈ W₀ := hW₀
  have h1 : ∀ᶠ x in 𝓝 X.center, x ∈ W₀ ∧ ∀ z : (X.B.neg ∪ X.B.pos : Set (NodedSurface.sigma X.Y).S), HasMemForm X x z.2 e := h0.and (eventually_all.2 fun z => (hform z.1 z.2).eventually)
  obtain ⟨W₁, h2, hW₁, hcW⟩ := _root_.eventually_nhds_iff.1 h1
  let W : Set (Building H 3 (δ.δ 0).δ) := {β | ∃ x : X.Sp 0, x ∈ W₁ ∧ ∃ hx : x ∈ X.O, Nonempty (Building.Iso β (X.glued x hx))}
  have hWi : IsoInvariant W := fun α β ⟨f⟩ ⟨x, hx0, hx, ⟨g⟩⟩ => ⟨x, hx0, hx, ⟨f.symm.trans g⟩⟩
  have hsel : ∀ β : Building H 3 (δ.δ 0).δ, β ∈ W → ∃ (x : X.Sp 0) (_ : x ∈ W₁) (hx : x ∈ X.O) (_ : Building.Iso β (X.glued x hx)), True := fun β ⟨x, hx0, hx, ⟨g⟩⟩ => ⟨x, hx0, hx, g, trivial⟩
  choose y y0 y1 f _ using hsel
  let d : DiscFam δ := fun β ζ => if h : β ∈ W then DiscAt.pull (f β h).φ (e (y β h) (y1 β h) ((f β h).φ.φ ζ)) else Perturbation.DiscAt.mk (Classical.arbitrary _)
  have hval : ∀ β (h : β ∈ W) ζ, d β ζ = DiscAt.pull (f β h).φ (e (y β h) (y1 β h) ((f β h).φ.φ ζ)) := fun β h ζ => dif_pos h
  have hnat : Natural W d := by
    intro α β g hα ζ hζ
    have hβ : β ∈ W := hWi _ _ ⟨g⟩ hα
    rw [hval β hβ, hval α hα]
    have k := hinv _ (h2 _ (y0 α hα)).1 _ (h2 _ (y0 β hβ)).1 (y1 α hα) (y1 β hβ) (((f α hα).symm.trans g).trans (f β hβ)) ((f α hα).φ.φ ζ) (((f α hα).mem_free ζ).2 hζ)
    rw [← k]
    refine (DiscAt.pull_trans _ _ _).trans ((DiscAt.pull_congr (fun x => ?_) (e (y β hβ) (y1 β hβ))).trans (DiscAt.pull_trans _ _ _).symm)
    exact (congrArg (fun x => (f β hβ).φ.φ (g.φ.φ x)) ((f α hα).φ.symm_φ_apply x)).symm
  have hagree : ∀ x ∈ W₁, ∀ hx : x ∈ X.O, X.glued x hx ∈ W ∧ ∀ ζ ∈ (X.glued x hx).data.neg ∪ (X.glued x hx).data.pos, d (X.glued x hx) ζ = e x hx ζ := fun x hx0 hx => by
    have h3 : X.glued x hx ∈ W := ⟨x, hx0, hx, ⟨Building.Iso.refl _⟩⟩
    exact ⟨h3, fun ζ hζ => (hval _ h3 ζ).trans (hinv x (h2 _ hx0).1 _ (h2 _ (y0 _ h3)).1 hx (y1 _ h3) (f _ h3) ζ hζ)⟩
  refine ⟨W, d, IsDiscField.of_exists hWi hnat fun α ⟨x, hx0, hx, g⟩ => ⟨X, x, hx, g, ?_, fun z hz => ?_⟩, ?_⟩
  · filter_upwards [hW₁.mem_nhds hx0] with x' hx' hx'' using (hagree x' hx' hx'').1
  · refine ((h2 x hx0).2 ⟨z, hz⟩).hasDiscForm ?_
    filter_upwards [hW₁.mem_nhds hx0] with x' hx' hx'' using (hagree x' hx' hx'').2
  · filter_upwards [hW₁.mem_nhds hcW] with x' hx' hx'' using hagree x' hx' hx''

/-! ## 5. The conclusion -/

/-- **The local forms of the coordinates near `p`**, a statement: for charts at `p` and at the pieces, large `σ` and large `L` there are coordinates at the free punctures of the members of the chart `X` at `p` which have the local form, are carried by a decomposition of the member near the identity, and are the coordinates `w` on the trivial cylinders. The coordinates may depend on all choices; no compatibility with isomorphisms is asked. -/
def HasLocalDiscs (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) : Prop :=
  ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∃ e : MemDiscs X, (∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), HasMemForm X X.center hz e) ∧
      ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, (∃ G : NearDec Φ Φb db σ U 𝒩 L x hx, G.D.CarriesDiscs (moved G.Ψ₀ (e x hx))) ∧ HasCylDiscAt (X.glued x hx) (e x hx)

/-- **Fields of discs near `p` from the local forms.** The hypotheses: the decompositions near the identity exist and are unique, with the names of the ends, the pieces have good decompositions into themselves, and the automorphisms of `p` keep the fields `d_b`. -/
theorem hasDiscsNear_of_local {p : Building H 3 (δ.δ 0).δ} [p.Partition] [p.InvariantParts] [∀ c, (p.piece c).Partition] (hw : ∀ c, (p.piece c).IsWhole) {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hdb : ∀ b, IsDiscField (V b) (db b)) (hVb : ∀ b, p.piece b ∈ V b) (hU : UniqueEndsNearId p db) (hE : NearDecompositionId stdRho p db fun _ => True)
    {Λb : p.floorPieces → FormSpace δ → ℚ≥0} (hN : ∀ c, NearGood (p.piece c) (fun _ => db c) (fun _ => Λb c) (Λb c) (db c)) (hs : ∀ (h : Building.Iso p p) (b b' : p.floorPieces) (g : Building.Iso (p.piece b) (p.piece b')), (∀ y, p.pieceIncl b' (g.φ.φ y) = h.φ.φ (p.pieceIncl b y)) → db b = db b') (hD : HasLocalDiscs p db) : HasDiscsNear p db := by
  intro X Xb Φ Φb hX hXb
  filter_upwards [hU V hdb hVb X Xb Φ Φb hX hXb, eventually_refineAt (Φ := Φ) (Φb := Φb) hw hdb hVb hXb hN, hD X Xb Φ Φb hX hXb] with σ ⟨U, hUn, 𝒩, a1⟩ a2 a3
  refine ⟨U, hUn, 𝒩, ?_⟩
  filter_upwards [a1, a2 U hUn 𝒩, a3 U hUn 𝒩, eventually_gt_atTop 0] with L b1 b2 ⟨e, b3, c2⟩ hL
  have c1 : ∀ᶠ x in 𝓝 X.center, UniqueAt Φ Φb db σ U 𝒩 L x := b1.mono fun x h hx G G' => h hx G.α G.Ψ₀ G.q G.hq G.β G.Ψ G.D G'.α G'.Ψ₀ G'.q G'.hq G'.β G'.Ψ G'.D G.mem G'.mem G.exact G'.exact G.near G'.near
  obtain ⟨W₀, hW₀, hinv⟩ := exists_invariantOn hE hs hX hXb hL c1 b2 c2
  obtain ⟨W, d, hd, hW⟩ := exists_discField_of_invariantOn hW₀ hinv b3
  refine ⟨W, d, hd, hd.invariant _ _ ⟨Φ.symm⟩ (hW.self_of_nhds X.center_mem).1, ?_⟩
  filter_upwards [c1, c2, hW] with x f1 f2 f3 hx α Ψ₀ q hq β Ψ D m1 m2 m3
  obtain ⟨⟨A, hA⟩, cA⟩ := f2 hx
  have hα : α ∈ W := hd.invariant _ _ ⟨Ψ₀.symm⟩ (f3 hx).1
  have h1 : ∀ ζ ∈ α.data.neg ∪ α.data.pos, d α ζ = moved Ψ₀ (e x hx) α ζ := fun ζ hζ => by
    rw [moved_self, ← (f3 hx).2 _ ((Ψ₀.mem_free ζ).2 hζ)]
    exact (hd.natural _ _ Ψ₀ hα ζ hζ).symm
  refine ⟨(NearDec.carries hL f1 A ⟨α, Ψ₀, q, hq, β, Ψ, D, m1, m2, m3⟩ hA).congr_free h1, fun y hy hc => ?_⟩
  rw [h1 y hy]
  exact cA.pullback Ψ₀ y hy hc

/-- **Coherent fields near every product of solutions**: `CoherentDiscsNear`, from the local forms near every building. -/
theorem coherentDiscsNear_of_local {K : Type} [PartKeys δ K] {R : CRRep δ}
    (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → UniqueEndsNearId p db)
    (hC : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → NearDecompositionCont stdRho p db)
    (hM : ∀ X : ChartData δ, X.IsFull → ∀ d : DiscFam δ, HasStraightMembers X d)
    (hD : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → HasLocalDiscs p db) : CoherentDiscsNear δ K R := by
  refine coherentDiscsNear_of_hasDiscsNear hU hC hM fun hc 𝒟 a h𝒟 _ p t hp => ?_
  letI Ip : p.Partition := DataKeys.part a p
  obtain ⟨hpa, -, -, hsol⟩ := mem_prodSols.1 hp
  have hgood : ∀ b : p.floorPieces, IsGood R stdRho 𝒟 (DataKeys.key a p b) := fun b => (h𝒟.isGood_piece hc hp b).2.2
  obtain ⟨Vb, hdb, hVb⟩ := exists_pieceFields hpa hsol hgood
  haveI : p.InvariantParts := ⟨fun f => DataKeys.carries a p p hpa f⟩
  letI Ic : ∀ c : p.floorPieces, (p.piece c).Partition := fun c => DataKeys.part (DataKeys.key a p c) (p.piece c)
  have hng := fun c : p.floorPieces => nearGood_piece hpa c (hsol c) (hgood c) hU hC hM
  exact hasDiscsNear_of_local (fun c => (hng c).1) hdb hVb (hU p _ Vb hdb hVb) (hC p _ Vb hdb hVb).toId (Λb := fun b => (𝒟 (DataKeys.key a p b)).Λ) (fun c => (hng c).2) (fun h b b' g hg => by rw [DataKeys.key_iso a p p hpa h b b' g hg]) (hD p _ Vb hdb hVb)

end SFT
