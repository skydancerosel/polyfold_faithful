import SFT.Perturbation.CollarExistsVisible

/-!
# Decompositions along isomorphisms of the surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4 (iii).

`e` is an isomorphism of the surfaces of `α` and `α'` along which the maps agree off a set `S ⊆ α` (`BuildingData.AgreesAlong`).

* `CylJoined.along`: the chains of interfaces and trivial cylinders correspond to each other, if the trivial cylinders do. For two members of a chart near the centre, with the same domain, this is so (`trivial_iff_of_agreesOff`), since the parts of the buildings have the same areas.
* `exists_floor`: the image of a connected piece of small depth lies in one floor.
* **`Decomposition.exists_along`**: if no point of a piece of depth `< L + 4` goes to `S`, then `e ∘ Θ` is an exact decomposition of `α'` into the same buildings. The straightening does not read the map of `α` at larger depths.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Decomposition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. Trivial cylinders -/

section Along

variable {X Y : NodedSurface} {B : BuildingData H X} {B' : BuildingData H Y} {e : X.Iso Y} {S : Set X.S}

theorem along_posAll (h : BuildingData.AgreesAlong e B B' S) (x : X.S) : e.φ x ∈ B'.posAll ↔ x ∈ B.posAll :=
  or_congr (h.pos x) ((e.surjective.exists).trans (exists_congr fun z => h.isIface x z))

theorem along_negAll (h : BuildingData.AgreesAlong e B B' S) (x : X.S) : e.φ x ∈ B'.negAll ↔ x ∈ B.negAll :=
  or_congr (h.neg x) ((e.surjective.exists).trans (exists_congr fun z => h.isIface z x))

theorem along_component {X Y : NodedSurface} (e : X.Iso Y) (x y : X.S) : e.φ y ∈ connectedComponent (e.φ x) ↔ y ∈ connectedComponent x := by
  have h1 : ∀ x y : X.S, y ∈ connectedComponent x → e.φ y ∈ connectedComponent (e.φ x) := fun x y h => e.φ.continuous.image_connectedComponent_subset x ⟨y, h, rfl⟩
  refine ⟨fun h => ?_, h1 x y⟩
  have h2 := e.φ.symm.continuous.image_connectedComponent_subset (e.φ x) ⟨_, h, rfl⟩
  have h3 : ∀ z, e.φ.symm (e.φ z) = z := e.φ.symm_apply_apply
  rwa [h3, h3] at h2

theorem along_cylPair (h : BuildingData.AgreesAlong e B B' S) (hT : ∀ t, B'.IsTrivialCyl (e.φ t) ↔ B.IsTrivialCyl t) (x y : X.S) : B'.IsCylPair (e.φ x) (e.φ y) ↔ B.IsCylPair x y :=
  and_congr (along_negAll h x) (and_congr (along_posAll h y) (and_congr (along_component e x y) (hT x)))

theorem _root_.SFT.Perturbation.CylJoined.along (h : BuildingData.AgreesAlong e B B' S) (hT : ∀ t, B'.IsTrivialCyl (e.φ t) ↔ B.IsTrivialCyl t) {x y : X.S} (hxy : CylJoined B x y) : CylJoined B' (e.φ x) (e.φ y) := by
  induction hxy with
  | refl => exact .refl
  | tail _ h1 ih => exact ih.tail (h1.imp (Or.imp (h.isIface _ _).2 (h.isIface _ _).2) (Or.imp (along_cylPair h hT _ _).2 (along_cylPair h hT _ _).2))

end Along

/-- **The trivial cylinders of two members with the same domain** are the same, if the parts of both buildings have the areas of the parts of the centre. -/
theorem trivial_iff_of_agreesOff [CompactSpace Q] {X : ChartData δ} {x x' : X.Sp 0} (hx : x ∈ X.O) (hx' : x' ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO x) H X.B.u (X.glued x hx).data.u) (ha' : SameAreas (X.𝓕.agrees_parO x') H X.B.u (X.glued x' hx').data.u)
    (h1 : MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) = MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x'.1)) {e : (X.glued x hx).dom.Iso (X.glued x' hx').dom} (h2 : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), e.φ (X.pr x y) = X.pr x' y)
    (t : (X.glued x hx).dom.S) : (X.glued x' hx').data.IsTrivialCyl (e.φ t) ↔ (X.glued x hx).data.IsTrivialCyl t := by
  have : LocallyConnectedSpace (X.glued x hx).dom.S := ChartedSpace.locallyConnectedSpace E2 _
  have : LocallyConnectedSpace (X.glued x' hx').dom.S := ChartedSpace.locallyConnectedSpace E2 _
  have c1 : IsClopen (connectedComponent t) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have c2 : IsClopen (connectedComponent (e.φ t)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨W, hW, h3⟩ := exists_clopen_lift (X.𝓕.agrees_parO x) c1
  have h4 := ChartData.trivial_iff_glued hx ha hW c1 h3
  have h5 := ChartData.trivial_iff_glued hx' ha' hW c2 fun y hy => by
    have h6 := h2 y (h1 ▸ hy)
    refine Iff.trans ?_ (h3 y (h1 ▸ hy))
    rw [show X.pr x' y = e.φ (X.pr x y) from h6.symm]
    exact along_component e t _
  have k1 : (∀ ζ ∈ connectedComponent t, (X.glued x hx).data.IsTrivialCyl ζ) ↔ (X.glued x hx).data.IsTrivialCyl t := ⟨fun h => h t mem_connectedComponent, fun h ζ hζ => h.of_mem hζ⟩
  have k2 : (∀ ζ ∈ connectedComponent (e.φ t), (X.glued x' hx').data.IsTrivialCyl ζ) ↔ (X.glued x' hx').data.IsTrivialCyl (e.φ t) := ⟨fun h => h _ mem_connectedComponent, fun h ζ hζ => h.of_mem hζ⟩
  rw [← k1, ← k2, h4, h5]

/-! ## 2. Floors -/

section Move

variable {K : Type} [Finite K] {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)}

/-- The point `(s, t)`, `0 < s < M`, of a disc has depth `< M`. -/
theorem polar_shallow {D : Decomposition ρ L d β α} {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) {z : ℝ × ℝ} (h0 : 0 < z.1) {M : ℝ} (hz : z.1 < M) : (⟨e.1, (β e.1).dom.polar (D.φ e) z⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := by
  have h1 : ‖expPolar z‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  obtain ⟨h2, h3⟩ := symm_mem_endDiscs D.discs he h1
  intro e' he'' hp
  obtain rfl := D.discs.disj e he e' he'' _ h2 hp
  refine lt_of_lt_of_eq ?_ (congrArg norm h3).symm
  rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

theorem self_notMem_shallow {D : Decomposition ρ L d β α} {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) (M : ℝ) : e ∉ D.shallow M := fun h => by
  have h1 := (D.isDisc _ he).choose
  have h2 : e ∈ (endDiscs D.φ).D e := mem_endDiscs.2 ⟨h1.1, by rw [h1.2.1, norm_zero]; exact one_pos⟩
  have h3 := h e he h2
  rw [show (endDiscs D.φ).h e e = 0 from (endDiscs_h D.φ e e.2).trans h1.2.1, norm_zero] at h3
  exact absurd h3 (Real.exp_pos _).not_gt

/-- **The image of a connected piece of small depth lies in one floor of `α`**, if it contains no punctures. -/
theorem exists_floor {D : Decomposition ρ L d β α} (hD : D.IsExact N) (hL : 0 < L) (pl : ∀ b, (β b).IsPlain) (hc : ∀ b, (β b).cls.IsConn) (hS : ∀ y ∈ D.shallow (L + 4), D.Θ y ∉ α.data.punct) (b : K) :
    ∃ m : ℕ, ∀ y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → α.data.floor (D.Θ ⟨b, y⟩) = m := by
  classical
  let f : (β b).dom.S → ℕ := fun y => α.data.floor (D.Θ ⟨b, y⟩)
  have hf : ∀ y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → ∀ᶠ y' in 𝓝 y, f y' = f y := fun y hy =>
    (hD.isLocalHolIso hL hy).mdifferentiableAt.continuousAt.eventually ((IsLocallyConstant.iff_eventually_eq _).1 α.isBuilding.floor_const _)
  -- the floor on the discs
  have hdisc : ∀ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, ∃ m, ∀ y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩ → f y = m := fun ⟨z, he⟩ => by
    have hS : IsPreconnected (Ioo 0 (L + 4) ×ˢ (univ : Set ℝ)) := isPreconnected_Ioo.prod isPreconnected_univ
    refine ⟨f ((β b).dom.polar (D.φ ⟨b, z⟩) (1, 0)), fun y hy hyD => ?_⟩
    obtain ⟨h1, h2⟩ := mem_endDiscs.1 hyD
    have h3 : D.φ ⟨b, z⟩ y ≠ 0 := fun h0 => by
      have h4 := hy _ he hyD
      rw [endDiscs_h, h0, norm_zero] at h4
      exact absurd h4 (Real.exp_pos _).not_gt
    obtain ⟨⟨s, t⟩, hz, -⟩ := exists_expPolar_eq h3
    have h4 : (β b).dom.polar (D.φ ⟨b, z⟩) (s, t) = y := by rw [NodedSurface.polar, hz, (D.φ ⟨b, z⟩).left_inv h1]
    have hs : 0 < s := by
      rw [← hz, GWMemoir.norm_expPolar] at h2
      have := Real.exp_lt_one_iff.1 h2; nlinarith [Real.pi_pos]
    have hs' : s < L + 4 := by
      have h5 := hy _ he hyD
      rw [endDiscs_h, ← hz, GWMemoir.norm_expPolar] at h5
      have := Real.exp_lt_exp.1 h5; nlinarith [Real.pi_pos]
    rw [← h4]
    refine hS.constant (f := fun z' => f ((β b).dom.polar (D.φ ⟨b, z⟩) z')) (fun w hw => ContinuousAt.continuousWithinAt ?_) (x := (s, t)) (y := (1, 0)) ⟨⟨hs, hs'⟩, trivial⟩ ⟨⟨one_pos, by linarith⟩, trivial⟩
    have h1 : ‖expPolar w‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos, hw.1.1])
    have h2 : ContinuousAt (fun z' => (β b).dom.polar (D.φ ⟨b, z⟩) z') w := ContinuousAt.comp (g := (D.φ ⟨b, z⟩).symm) ((D.φ ⟨b, z⟩).continuousAt_symm (mem_target_of_isDiscs D.discs he h1)) continuous_expPolar.continuousAt
    have h3 : ContinuousAt f ((β b).dom.polar (D.φ ⟨b, z⟩) w) := continuousAt_const.congr ((hf _ (polar_shallow (e := ⟨b, z⟩) he hw.1.1 hw.1.2)).mono fun _ h => h.symm)
    exact ContinuousAt.comp (g := f) h3 h2
  choose m hm using hdisc
  let g : (β b).dom.S → ℕ := fun y => if h : ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩ then m h.choose else f y
  have hg1 : ∀ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, ∀ y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩ → g y = m e := fun e y hy => by
    have h : ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩ := ⟨e, hy⟩
    have h1 := h.choose_spec
    have h2 := D.discs.disj _ h.choose.2 _ e.2 _ h1 hy
    exact (dif_pos h).trans (congrArg m (Subtype.ext (eq_of_heq (Sigma.mk.inj h2).2)))
  have hg2 : ∀ y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → g y = f y := fun y hy => by
    by_cases h : ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩
    · obtain ⟨e, he⟩ := h
      rw [hg1 e y he, hm e y hy he]
    · exact dif_neg h
  have hout : ∀ y, (¬ ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩) → (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun y h => by
    rintro ⟨a, z⟩ he h'
    obtain ⟨_, h3, -, -⟩ := exists_of_mem_endDiscs h'
    obtain rfl : b = a := congrArg Sigma.fst h3
    exact absurd ⟨⟨z, he⟩, h'⟩ h
  have hloc : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    by_cases h : ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩
    · obtain ⟨e, he⟩ := h
      filter_upwards [(((isTop_endDiscs D.discs).isOpen _ e.2).preimage continuous_sigmaMk).mem_nhds he] with y' hy'
      rw [hg1 e y' hy', hg1 e y he]
    · have h1 := hout y h
      filter_upwards [hf y h1, ((isOpen_shallow (D := D) (M := L + 4) (by linarith)).preimage (continuous_sigmaMk (i := b))).mem_nhds h1] with y' k1 k2
      rw [hg2 y' k2, hg2 y h1, k1]
  have hnode : ∀ x y, s(x, y) ∈ (β b).dom.nodes → g x = g y := fun x y hxy => by
    have k : ∀ z ∈ (β b).dom.nodalPts, (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun z hz => by
      refine hout z ?_
      rintro ⟨⟨w, he⟩, h⟩
      have h1 := hD.clean ⟨b, w⟩ he z (Or.inr hz) h
      have h2 : z ∈ (β b).data.neg ∪ (β b).data.pos := by rw [h1]; exact he
      exact disjoint_left.1 (β b).isBuilding.isShape.free_nodal (h2.elim (fun h => Or.inl (Or.inl h)) Or.inr) hz
    have hx := k x ⟨_, hxy, Sym2.mem_mk_left _ _⟩
    have hy := k y ⟨_, hxy, Sym2.mem_mk_right _ _⟩
    rw [hg2 x hx, hg2 y hy]
    rcases α.isBuilding.floor_node _ _ (hD.node b x y hxy) with h | h | h
    · exact h
    · exact absurd (Or.inl (Or.inr ⟨_, h⟩)) (hS _ hx)
    · exact absurd (Or.inr (Or.inr ⟨_, h⟩)) (hS _ hx)
  by_cases h : Nonempty (β b).dom.S
  · obtain ⟨x₀⟩ := h
    exact ⟨g x₀, fun y hy => (hg2 y hy).symm.trans (eq_of_locallyConstant hloc hnode (Building.pieceOf_eq_of_isConn (hc b) y x₀))⟩
  · exact ⟨0, fun x => (h ⟨x⟩).elim⟩

/-! ## 3. The decomposition of `α'` -/

variable {e : α.dom.Iso α'.dom} {S : Set α.dom.S}

/-- **The decomposition `e ∘ Θ`**, for the shifts `s_b` of the floors in which the pieces lie. -/
def _root_.SFT.Decomposition.along (D : Decomposition ρ L d β α) (hL : 0 < L) (hρ : IsStraightening ρ) (h : BuildingData.AgreesAlong e α.data α'.data S) (hT : ∀ t, α'.data.IsTrivialCyl (e.φ t) ↔ α.data.IsTrivialCyl t) (hp : α.data.punct ⊆ S)
    (hS : ∀ y ∈ D.shallow (L + 4), D.Θ y ∉ S) (s : K → ℝ) (hs : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → α'.data.a (e.φ (D.Θ ⟨b, y⟩)) = α.data.a (D.Θ ⟨b, y⟩) + s b) : Decomposition ρ L d β α' where
  r := D.r
  r_pos := D.r_pos
  r_lt := D.r_lt
  φ := D.φ
  𝔓 := D.𝔓
  Θ p := e.φ (D.Θ p)
  R := e.φ '' D.R
  ends := D.ends
  discs := D.discs
  isDisc := D.isDisc
  gluing := ⟨D.gluing.discs, D.gluing.pairs, fun t => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (D.gluing.onto x).1 hx
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, (D.gluing.onto _).2 ⟨p, hp, rfl⟩, rfl⟩, fun p hp q hq => e.φ.injective.eq_iff.trans (D.gluing.eq_iff p hp q hq)⟩
  rest x' hx' := by
    obtain ⟨x, rfl⟩ := e.surjective x'
    exact (hT x).2 (D.rest x fun h => hx' ⟨x, h, rfl⟩)
  hol b y hy := (show Intertwines α.dom.j α'.dom.j e.φ (D.Θ ⟨b, y⟩) from ⟨e.D _, (e.mdiff _).hasMFDerivAt, e.D_J _⟩).comp (θ := fun y => D.Θ ⟨b, y⟩) (D.hol b y hy)
  free b ζ hζ h' := (h.punct _).2 (D.free b ζ hζ h')
  c b := D.c b - s b
  map b y hy h' := by
    have h0 : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun e he hp => absurd hp (h' e he)
    obtain ⟨h2, h3⟩ := D.map b y hy h'
    refine ⟨h2.trans (h.comm_u _ (fun h1 => hS _ h0 (hp h1)) (hS _ h0)).symm, ?_⟩
    rw [h3, hs b y h0]; ring
  map_end e' he s' t hs' := by
    refine (D.map_end e' he s' t hs').trans (hρ.congr _ _ _ _ _ hL (fun z h0 hz => ?_) (s', t) hs')
    have h4 : (⟨e'.1, (β e'.1).dom.polar (D.φ e') z⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := polar_shallow he h0 (by linarith)
    refine Prod.ext ?_ (h.comm_u _ (fun h1 => hS _ h4 (hp h1)) (hS _ h4)).symm
    change α.data.a _ + D.c e'.1 = α'.data.a (e.φ _) + (D.c e'.1 - s e'.1)
    rw [hs e'.1 _ h4]; ring

theorem along_isExact {D : Decomposition ρ L d β α} (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (h : BuildingData.AgreesAlong e α.data α'.data S) (hT : ∀ t, α'.data.IsTrivialCyl (e.φ t) ↔ α.data.IsTrivialCyl t) (hp : α.data.punct ⊆ S)
    (hS : ∀ y ∈ D.shallow (L + 4), D.Θ y ∉ S) (s : K → ℝ) (hs : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → α'.data.a (e.φ (D.Θ ⟨b, y⟩)) = α.data.a (D.Θ ⟨b, y⟩) + s b) : (D.along hL hρ h hT hp hS s hs).IsExact N where
  coord := hD.coord
  long := hD.long
  clean := hD.clean
  joined e' he h0 := (hD.joined e' he h0).along h hT
  free b ζ hζ h' := by
    obtain ⟨x, hx, h1⟩ := hD.free b ζ hζ h'
    exact ⟨e.φ x, hx.imp (h.neg _).2 (h.pos _).2, h1.along h hT⟩
  exists_free x' hx' := by
    obtain ⟨x, rfl⟩ := e.surjective x'
    refine (hD.exists_free x (hx'.imp (h.neg _).1 (h.pos _).1)).imp ?_ ?_
    · rintro ⟨b, ζ, h1, h2, h3⟩
      exact ⟨b, ζ, h1, h2, h3.along h hT⟩
    · rintro ⟨y, h1, h2, h3⟩
      exact ⟨e.φ y, h1.imp (h.neg _).2 (h.pos _).2, fun h4 => h2 (e.injective h4), h3.along h hT⟩
  mark x' := by
    obtain ⟨x, rfl⟩ := e.surjective x'
    rw [h.mark, hD.mark]
    exact ⟨fun ⟨b, y, h1, h2⟩ => ⟨b, y, h1, congrArg e.φ h2⟩, fun ⟨b, y, h1, h2⟩ => ⟨b, y, h1, e.injective h2⟩⟩
  node b y y' h' := by
    rw [← e.nodes]
    exact ⟨_, hD.node b y y' h', rfl⟩
  exists_node x₁ x₂ h' := by
    obtain ⟨x, rfl⟩ := e.surjective x₁
    obtain ⟨x', rfl⟩ := e.surjective x₂
    have h1 : α.data.IsNode x x' := by
      refine ⟨?_, by rw [← h.floor, ← h.floor]; exact h'.2⟩
      have h2 := h'.1
      rw [← e.nodes] at h2
      obtain ⟨z, h3, h4⟩ := h2
      have h5 : Sym2.map e.φ z = Sym2.map e.φ s(x, x') := h4
      rwa [Sym2.map.injective e.injective h5] at h3
    obtain ⟨b, y, y', h2, h3, h4⟩ := hD.exists_node x x' h1
    exact ⟨b, y, y', h2, congrArg e.φ h3, congrArg e.φ h4⟩

/-- **A decomposition of `α` gives one of `α'`**, if the maps agree at the points `Θ(y)`, `y` of depth `< L + 4`. -/
theorem _root_.SFT.Decomposition.exists_along {D : Decomposition ρ L d β α} (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (pl : ∀ b, (β b).IsPlain) (hc : ∀ b, (β b).cls.IsConn) (h : BuildingData.AgreesAlong e α.data α'.data S)
    (hT : ∀ t, α'.data.IsTrivialCyl (e.φ t) ↔ α.data.IsTrivialCyl t) (hp : α.data.punct ⊆ S) (hS : ∀ y ∈ D.shallow (L + 4), D.Θ y ∉ S) :
    ∃ D' : Decomposition ρ L d β α', D'.IsExact N ∧ (∀ y, D'.Θ y = e.φ (D.Θ y)) ∧ ∀ b, D'.core b = D.core b := by
  choose m hm using exists_floor hD hL pl hc fun y hy h1 => hS y hy (hp h1)
  obtain ⟨c, hc'⟩ := h.comm_a
  have hs : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → α'.data.a (e.φ (D.Θ ⟨b, y⟩)) = α.data.a (D.Θ ⟨b, y⟩) + c (m b) := fun b y hy => by
    rw [hc' _ (fun h1 => hS _ hy (hp h1)) (hS _ hy), hm b y hy]
  exact ⟨D.along hL hρ h hT hp hS _ hs, along_isExact hD hL hρ h hT hp hS _ hs, fun _ => rfl, fun _ => rfl⟩

end Move

/-! ## 4. Tests whose open sets avoid the ends -/

section Shrink

variable {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}

/-- **A finer test**, whose open sets lie in one compact part of the core. -/
theorem exists_shrink (𝒩 : PieceTest Φ Φb) : ∃ (𝒩' : PieceTest Φ Φb) (T : Set (NodedSurface.sigma X.Y).S), Core X T ∧ (∀ b i, 𝒩'.V b i ⊆ T) ∧
    ∀ {ρ : EndStraightening H} {L : ℝ} {d : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L d β α) {x : X.Sp 0} {hx : x ∈ X.O} (Ψ₀ : Building.Iso α (X.glued x hx)) {q : ∀ b, (Xb b).Sp 0}
      {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), D.IsNearId Φ Φb 𝒩' Ψ₀ Ψ → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ := by
  have h1 : ∀ b i, ∃ T : Set (NodedSurface.sigma X.Y).S, IsCompact T ∧ (fun y => placeOf Φ Φb ⟨b, y⟩) '' 𝒩.C b i ⊆ interior T ∧ T ⊆ (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ ∩ 𝒩.V b i := fun b i => by
    refine exists_compact_between ((𝒩.compact b i).image ((isOpenEmbedding_placeOf Φ Φb).continuous.comp continuous_sigmaMk)) ((X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl.inter (𝒩.isOpen b i)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨placeOf_notMem Φ Φb (𝒩.off b i y hy), 𝒩.mem b i y hy _ ((pieceRel_iff Φ Φb _ _ _).2 rfl)⟩
  choose T t1 t2 t3 using h1
  refine ⟨⟨𝒩.m, 𝒩.C, fun b i => interior (T b i), 𝒩.compact, 𝒩.off, fun _ _ => isOpen_interior, fun b i y hy s hs => by rw [(pieceRel_iff Φ Φb _ _ _).1 hs]; exact t2 b i ⟨y, hy, rfl⟩⟩, ⋃ b, ⋃ i, T b i, ⟨isCompact_iUnion fun b => isCompact_iUnion fun i => t1 b i, fun y hy => ?_⟩, fun b i => interior_subset.trans ((subset_iUnion (T b) i).trans (subset_iUnion (fun b => ⋃ i, T b i) b)), ?_⟩
  · obtain ⟨b, hy⟩ := mem_iUnion.1 hy
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    exact (t3 b i hy).1
  · intro ρ L d β α D x hx Ψ₀ q hq Ψ h b i y hy
    obtain ⟨s, h1, h2⟩ := h b i y hy
    exact ⟨s, (t3 b i (interior_subset h1)).2, h2⟩

end Shrink

end SFT.Perturbation
