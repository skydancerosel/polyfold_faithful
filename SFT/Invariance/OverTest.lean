import SFT.Perturbation.OneFloorNear

/-!
# The components of the parts of a decomposition over a part of the limit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18.

Let `D` be an exact decomposition of the member `Ψ(x)` of a chart at `p` into members `Ψ_b(q_b)` of charts at the pieces of `p`, and let `S ⊆ Ψ(x)` be a part which lies over the set `W` of `p`.

* `Decomposition.IsExact.exists_locFun`: a locally constant function of `Θ(y)` is a locally constant function of `y`, which agrees at nodal pairs.
* **`exists_overTest`**: if `D` is near the identity for a test which depends on the charts only, then for the points `[s]` of small depth `Θ([s]) ∈ S` if and only if the point `s` of the piece `b` lies in `W`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface BuildingDisks SFT.Perturbation

section LocFun

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {ρ : EndStraightening H}
  {K : Type} [Finite K] {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {D : Decomposition ρ L d β α} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)}

/-- A locally constant function of `Θ` is the same at all points of the disc at an end above the depth `L + 4`. -/
theorem Decomposition.IsExact.locConst_disc {F : α.dom.S → ℕ} (hF : IsLocallyConstant F) (hD : D.IsExact N) (hL : 0 < L) {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) {y : (β e.1).dom.S} (hy : (⟨e.1, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e)
    (hs : (⟨e.1, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4)) : F (D.Θ ⟨e.1, y⟩) = F (D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) (1, 0)⟩) := by
  have ht : ball (0 : ℂ) 1 ⊆ (D.φ e).target := fun z hz => mem_target_of_isDiscs D.discs he (mem_ball_zero_iff.1 hz)
  have hm : ∀ z : ℝ × ℝ, 0 < z.1 → z.1 < L + 4 → (⟨e.1, (β e.1).dom.polar (D.φ e) z⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun z h0 hz => by
    have h1 : ‖expPolar z‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    obtain ⟨h2, h3⟩ := symm_mem_endDiscs D.discs he h1
    intro e' he'' hp
    obtain rfl := D.discs.disj e he e' he'' _ h2 hp
    refine lt_of_lt_of_eq ?_ (congrArg norm h3).symm
    rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  let S : Set (ℝ × ℝ) := Ioo 0 (L + 4) ×ˢ univ
  have hS : IsPreconnected S := isPreconnected_Ioo.prod isPreconnected_univ
  have hfl : ∀ z ∈ S, ∀ z' ∈ S, F (D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z⟩) = F (D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z'⟩) := by
    intro z hz z' hz'
    refine hS.constant (f := fun z => F (D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z⟩)) (fun w hw => ContinuousAt.continuousWithinAt ?_) hz hz'
    have h1 : ‖expPolar w‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos, hw.1.1])
    have h2 : ContinuousAt (fun z => (β e.1).dom.polar (D.φ e) z) w := ContinuousAt.comp (g := (D.φ e).symm) ((D.φ e).continuousAt_symm (ht (mem_ball_zero_iff.2 h1))) continuous_expPolar.continuousAt
    have h3 := (hD.isLocalHolIso hL (hm w hw.1.1 hw.1.2)).mdifferentiableAt.continuousAt
    have h4 : ContinuousAt (fun z => D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z⟩) w := ContinuousAt.comp (g := fun y => D.Θ ⟨e.1, y⟩) h3 h2
    exact ContinuousAt.comp (g := F) hF.continuous.continuousAt h4
  obtain ⟨h1, h2⟩ := mem_endDiscs.1 hy
  have h5 : Real.exp (-2 * Real.pi * (L + 4)) < ‖D.φ e y‖ := lt_of_lt_of_eq (hs e he hy) (congrArg norm (endDiscs_h D.φ e y))
  have h3 : D.φ e y ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans h5)
  obtain ⟨⟨s, t⟩, hz, -⟩ := exists_expPolar_eq h3
  have h4 : (β e.1).dom.polar (D.φ e) (s, t) = y := by rw [NodedSurface.polar, hz, (D.φ e).left_inv h1]
  rw [← hz, GWMemoir.norm_expPolar] at h2 h5
  have h6 := Real.exp_lt_one_iff.1 h2
  have h7 := Real.exp_lt_exp.1 h5
  have h8 := hfl (s, t) ⟨⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩, mem_univ _⟩ (1, 0) ⟨⟨one_pos, by linarith⟩, mem_univ _⟩
  rwa [h4] at h8

/-- **A locally constant function `F` of `Θ` as a function on the piece**, if `F` is equal at the two points of each nodal pair: there is a function on `β_b` with the same properties, which is `F(Θ(y))` at all points `y` of small depth. -/
theorem Decomposition.IsExact.exists_locFun {F : α.dom.S → ℕ} (hF : IsLocallyConstant F) (hn : ∀ x y, s(x, y) ∈ α.dom.nodes → F x = F y) (hD : D.IsExact N) (hL : 0 < L) {b : K} (pl : (β b).IsPlain) :
    ∃ g : (β b).dom.S → ℕ, IsLocallyConstant g ∧ (∀ x y, s(x, y) ∈ (β b).dom.nodes → g x = g y) ∧ ∀ y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → g y = F (D.Θ ⟨b, y⟩) := by
  classical
  let g : (β b).dom.S → ℕ := fun y => if h : ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩ then
    F (D.Θ ⟨b, (β b).dom.polar (D.φ ⟨b, h.choose.1⟩) (1, 0)⟩) else F (D.Θ ⟨b, y⟩)
  have hdisc : ∀ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, ∀ y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩ → g y = F (D.Θ ⟨b, (β b).dom.polar (D.φ ⟨b, e.1⟩) (1, 0)⟩) := fun e y hy => by
    have h : ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩ := ⟨e, hy⟩
    have h1 : h.choose = e := Subtype.ext (eq_of_heq (Sigma.mk.inj (D.discs.disj _ h.choose.2 _ e.2 _ h.choose_spec hy)).2)
    refine (dif_pos h).trans ?_
    rw [h1]
  have hsh : ∀ y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → g y = F (D.Θ ⟨b, y⟩) := fun y hy => by
    by_cases h : ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩
    · obtain ⟨e, he⟩ := h
      exact (hdisc e y he).trans (hD.locConst_disc hF hL (e := ⟨b, e.1⟩) e.2 he hy).symm
    · exact dif_neg h
  have hoff : ∀ y, (¬ ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩) → ∀ M, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := fun y h M => by
    rintro ⟨a, z⟩ he h1
    obtain ⟨_, h2, -, -⟩ := exists_of_mem_endDiscs h1
    obtain rfl : b = a := congrArg Sigma.fst h2
    exact absurd ⟨⟨z, he⟩, h1⟩ h
  have hloc : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    by_cases h : ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩
    · obtain ⟨e, he⟩ := h
      filter_upwards [(((isTop_endDiscs D.discs).isOpen _ e.2).preimage (continuous_sigmaMk (i := b))).mem_nhds he] with y' hy'
      rw [hdisc e y' hy', hdisc e y he]
    · have h1 := hoff y h (L + 4)
      filter_upwards [((isOpen_shallow (D := D) (M := L + 4) (by linarith)).preimage (continuous_sigmaMk (i := b))).mem_nhds h1,
        (hD.isLocalHolIso hL h1).mdifferentiableAt.continuousAt.eventually ((IsLocallyConstant.iff_eventually_eq _).1 hF _)] with y' k1 k2
      rw [hsh y' k1, hsh y h1, k2]
  have hnode : ∀ x y, s(x, y) ∈ (β b).dom.nodes → g x = g y := fun x y hxy => by
    have k : ∀ z ∈ (β b).dom.nodalPts, z ∉ (β b).data.punct ∧ ∀ M, (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := fun z hz => by
      have k1 : z ∉ (β b).data.punct := fun h => by
        rw [pl.punct] at h
        exact disjoint_left.1 (β b).isBuilding.isShape.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) hz
      refine ⟨k1, hoff z ?_⟩
      rintro ⟨e, h⟩
      have := hD.clean ⟨b, e.1⟩ e.2 z (Or.inr hz) h
      exact k1 (by rw [pl.punct, this]; exact e.2)
    obtain ⟨k1, k2⟩ := k x ⟨_, hxy, Sym2.mem_mk_left _ _⟩
    obtain ⟨-, k4⟩ := k y ⟨_, hxy, Sym2.mem_mk_right _ _⟩
    rw [hsh x (k2 _), hsh y (k4 _)]
    exact hn _ _ (hD.node b x y hxy)
  exact ⟨g, hloc, hnode, hsh⟩

end LocFun

namespace Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {ρ : EndStraightening H}

/-- The point of the building at the centre of a chart, in the coordinates of the chart. -/
theorem ptAt_symm_eq {q : Building H 3 (δ.δ 0).δ} {Z : ChartData δ} (Ψ : Building.Iso q (Z.glued Z.center Z.center_mem)) (s : (NodedSurface.sigma Z.Y).S) : Ψ.φ.symm.φ (Z.pr Z.center s) = (readIso Ψ).φ.φ s := by
  rw [← apply_readIso Ψ]; exact Ψ.φ.φ.symm_apply_apply _

/-- **The points of small depth over the part `S`**: `Θ([s]) ∈ S` if and only if `s` lies in `W`. The test depends on the charts only, not on the part. -/
theorem exists_overTest (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (hXb : ∀ b, (Xb b).IsFull) :
    ∀ᶠ σ : ℝ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ (∀ b, ∀ q ∈ U b, ∀ hq : q ∈ (Xb b).O, ((Xb b).glued q hq).IsPlain) ∧
      ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (L : ℝ), 0 < L → ∀ (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O)
        (d : p.floorPieces → DiscFam δ) (D : Decomposition ρ L d (fun b => (Xb b).glued (q b) (hq b)) (X.glued x hx)) (N : ∀ b, ∀ y : ((Xb b).glued (q b) (hq b)).dom.S, Set (CoordAt ((Xb b).glued (q b) (hq b)).dom y)),
        (∀ b, q b ∈ U b) → D.HasRatio (fun _ => Building.Iso.refl _) σ → D.IsExact N → D.IsNearId Φ Φb 𝒩 (Building.Iso.refl _) (fun _ => Building.Iso.refl _) →
          ∀ (S : Set (X.glued x hx).dom.S) (W : Set p.dom.S), IsClopen S → (∀ y y', s(y, y') ∈ (X.glued x hx).dom.nodes → (y ∈ S ↔ y' ∈ S)) → IsClopen W → (∀ s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), X.pr x s ∈ S ↔ (readIso Φ).φ.φ s ∈ W) →
            ∀ b, ∀ s ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1), (⟨b, (Xb b).pr (q b) s⟩ : Σ b, ((Xb b).glued (q b) (hq b)).dom.S) ∈ D.shallow (L + 4) → (D.Θ ⟨b, (Xb b).pr (q b) s⟩ ∈ S ↔ ptAt Φb b s ∈ W) := by
  classical
  have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  choose Z hZ hZN hZc using fun b => (NodedSurface.sigma (Xb b).Y).exists_pts ((Xb b).hB.finite_punct.union (NodedSurface.sigma (Xb b).Y).finite_nodalPts)
  have hcore : ∀ b, Core (Xb b) (Z b) := fun b => ⟨(hZ b).isCompact, hZN b⟩
  choose η hη h1 using fun b => exists_free_lower (Xb b) (hcore b)
  have hpl : ∀ b, ((Xb b).glued (Xb b).center (Xb b).center_mem).IsPlain := fun b => (Building.isPlain_piece b).iso (Φb b)
  have hZf : ∀ b, Finite (Z b) := fun b => (hZ b).to_subtype
  have h2 : ∀ i : Σ b, Z b, ∃ K : Set (NodedSurface.sigma X.Y).S, IsCompact K ∧ placeOf Φ Φb ⟨i.1, i.2.1⟩ ∈ interior K ∧ K ⊆ (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ := fun i => by
    have : LocallyCompactSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyCompactSpace E2 _
    exact exists_compact_subset (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).isClosed.isOpen_compl (placeOf_notMem Φ Φb (hZN i.1 _ i.2.2))
  choose K hK hKi hKs using h2
  obtain ⟨𝒩, h𝒩⟩ := exists_nearTest (Z := fun b => NodedSurface.sigma (Xb b).Y) (S := NodedSurface.sigma X.Y) (N := fun b => (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) (r := pieceRel Φ Φb)
    (fun i : Σ b, Z b => {(⟨i.1, i.2.1⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S)}) (fun i => interior (K i) ∩ connectedComponent (placeOf Φ Φb ⟨i.1, i.2.1⟩)) (fun _ => isCompact_singleton)
    (fun i y hy => by rw [mem_singleton_iff.1 hy]; exact hZN i.1 _ i.2.2) (fun i => isOpen_interior.inter isOpen_connectedComponent)
    (fun i y hy s hs => by
      rw [mem_singleton_iff.1 hy] at hs
      rw [(pieceRel_iff Φ Φb _ _ _).1 hs]
      exact ⟨hKi i, mem_connectedComponent⟩)
  filter_upwards [eventually_all.2 fun b => (Real.tendsto_exp_atTop.atTop_mul_const (hη b)).eventually_ge_atTop 2] with σ hσ
  refine ⟨fun b => {q | (∀ y ∈ Z b, y ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar q.1)) ∧ ∀ (hq : q ∈ (Xb b).O) {γ : Building H 3 (δ.δ 0).δ}, Building.Iso γ ((Xb b).glued q hq) → γ.IsPlain},
    fun b => ((visible_center' (hcore b)).mono fun q h y hy => (h y hy).1).and ((hXb b).eventually_isPlain (hpl b)), fun b q h hq => h.2 hq (Building.Iso.refl _), 𝒩, ?_⟩
  filter_upwards [eventually_all.2 fun i => visible_center' (X := X) (K := K i) ⟨hK i, fun y hy => hKs i hy⟩] with x hxK hx L hL q hq d D N hU hr hD hI S W hS hSn hW hSW b
  let F : (X.glued x hx).dom.S → ℕ := fun y => if y ∈ S then 1 else 0
  have hF1 : ∀ y, F y = 1 ↔ y ∈ S := fun y => by by_cases h : y ∈ S <;> simp [F, h]
  have hF : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    by_cases h : y ∈ S
    · filter_upwards [hS.isOpen.mem_nhds h] with z hz; simp [F, h, hz]
    · filter_upwards [hS.compl.isOpen.mem_nhds h] with z hz; simp [F, h, show z ∉ S from hz]
  obtain ⟨g, g1, -, g2⟩ := hD.exists_locFun hF (fun y y' h => by by_cases h' : y ∈ S <;> simp [F, h', ← hSn y y' h]) hL ((hU b).2 (hq b) (Building.Iso.refl _))
  have hc : Continuous fun s => ptAt Φb b s := by
    have e1 : (fun s => ptAt Φb b s) = fun s => p.pieceIncl b ((readIso (Φb b)).φ.φ s) := funext fun s => congrArg (p.pieceIncl b) (ptAt_symm_eq (Φb b) s)
    rw [e1]; exact (p.agree_piece b).emb.emb.continuous.comp (readIso (Φb b)).φ.φ.continuous
  have hT : IsClopen {s : (NodedSurface.sigma (Xb b).Y).S | ptAt Φb b s ∈ W} := hW.preimage hc
  -- the values at the chosen points
  have h3 : ∀ z ∈ Z b, (g ((Xb b).pr (q b) z) = 1 ↔ ptAt Φb b z ∈ W) := fun z hz => by
    have hsh : pieceAt (fun _ => Building.Iso.refl _) b z ∈ D.shallow (L + 4) := fun e he h => absurd h (hr.pieceAt_notMem (h1 b) (hσ b) hz ((hU b).1 z hz) e he)
    obtain ⟨s, ⟨k1, k2⟩, k3⟩ := h𝒩 (fun y V => ∃ s ∈ V, D.Θ ⟨y.1, (Xb y.1).pr (q y.1) y.2⟩ = X.pr x s) (fun b j y hy => hI b j y hy) ⟨b, z, hz⟩ _ rfl
    have hWr : IsClopen ((readIso Φ).φ.φ ⁻¹' W) := hW.preimage (readIso Φ).φ.φ.continuous
    have k4 : (readIso Φ).φ.φ s ∈ W ↔ (readIso Φ).φ.φ (placeOf Φ Φb ⟨b, z⟩) ∈ W :=
      ⟨fun h => hWr.connectedComponent_subset h (connectedComponent_eq k2 ▸ mem_connectedComponent), fun h => hWr.connectedComponent_subset h k2⟩
    rw [readIso_placeOf] at k4
    have k5 := g2 _ hsh
    change g ((Xb b).pr (q b) z) = F (D.Θ ⟨b, (Xb b).pr (q b) z⟩) at k5
    rw [k5, hF1, k3]
    exact (hSW s (hxK ⟨b, z, hz⟩ s (interior_subset k1)).1).trans k4
  have h4 : IsClopen {s : ((Xb b).glued (q b) (hq b)).dom.S | g s = 1} := ⟨isClosed_eq g1.continuous continuous_const, g1.isOpen_fiber _⟩
  obtain ⟨W', hW', h5⟩ := exists_clopen_lift ((Xb b).𝓕.agrees_parO (q b)) h4
  intro s hs hsh
  obtain ⟨z, hz, hzs⟩ := hZc b s
  have h8 : z ∈ W' ↔ ptAt Φb b z ∈ W := (h5 z ((hU b).1 z hz)).symm.trans (h3 z hz)
  have h9 : ∀ {T : Set (NodedSurface.sigma (Xb b).Y).S}, IsClopen T → (z ∈ T ↔ s ∈ T) := fun {T} hT =>
    ⟨fun h => hT.connectedComponent_subset h (connectedComponent_eq hzs ▸ mem_connectedComponent), fun h => hT.connectedComponent_subset h hzs⟩
  rw [← hF1, ← g2 _ hsh]
  exact (h5 s hs).trans ((h9 hW').symm.trans (h8.trans (h9 hT)))

end Perturbation

end SFT
