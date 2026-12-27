import SFT.Perturbation.SameShapeData
import SFT.Perturbation.UniqueSurfacesCentre
import SFT.Perturbation.PieceLimitsAssembly

/-!
# Thin sets around the ends of the pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

* **`eventually_injOn`**: near the centre of a chart the projection to the glued surface is injective on a compact set without nodal points.
* `placeOf`: the inclusion of the surface of the chart `X_b` at a piece into the surface of the chart `X`; `pieceRel_iff`: the tests refer to it.
* `NearTest.ofFin`: tests indexed by a finite set.
* **`exists_thin`**: a test such that every decomposition near the identity carries the circles around the ends into thin sets which do not depend on the decomposition.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The projection near the centre -/

section Inj

variable (X : ChartData δ)

/-- **Near the centre the projection is injective on compact sets without nodal points.** -/
theorem eventually_injOn {K : Set (NodedSurface.sigma X.Y).S} (hK : IsCompact K) (hn : ∀ y ∈ K, y ∉ (NodedSurface.sigma X.Y).nodalPts) : ∀ᶠ x : X.Sp 0 in 𝓝 X.center,
    ∀ y ∈ K, ∀ y' ∈ K, y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) → y' ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) → X.pr x y = X.pr x y' → y = y' := by
  -- the points of `K` have a distance from the nodal points
  have h1 : ∀ (c : X.I) (z : nodalPts (X.Y c)), ∃ ε > 0, ∀ s ∈ (X.𝓕.𝔅.𝒟 c).disk z 1, (⟨c, s⟩ : (NodedSurface.sigma X.Y).S) ∈ K → ε ≤ ‖(X.𝓕.𝔅.𝒟 c).chart z s‖ := fun c z => by
    have hz : (⟨c, z.1⟩ : (NodedSurface.sigma X.Y).S) ∉ K := fun h => hn _ h (nodal_piece.2 z.2)
    have h2 : (Sigma.mk c ⁻¹' K)ᶜ ∈ 𝓝 z.1 := ((hK.isClosed.preimage continuous_sigmaMk).isOpen_compl).mem_nhds hz
    have h3 := SmallDiskStructure.isHolChart (𝒟 := X.𝓕.𝔅.𝒟 c) z
    have h4 : (0 : ℂ) ∈ ((X.𝓕.𝔅.𝒟 c).chart z).target := h3.2.1 ▸ ((X.𝓕.𝔅.𝒟 c).chart z).map_source h3.1
    have h5 : ((X.𝓕.𝔅.𝒟 c).chart z).symm 0 = z.1 := by rw [← h3.2.1]; exact ((X.𝓕.𝔅.𝒟 c).chart z).left_inv h3.1
    have h6 : ∀ᶠ w in 𝓝 (0 : ℂ), ((X.𝓕.𝔅.𝒟 c).chart z).symm w ∈ (Sigma.mk c ⁻¹' K)ᶜ := (((X.𝓕.𝔅.𝒟 c).chart z).continuousAt_symm h4).eventually (by rw [h5]; exact h2)
    obtain ⟨ε, hε, h7⟩ := Metric.eventually_nhds_iff_ball.1 h6
    refine ⟨ε, hε, fun s hs hsK => not_lt.1 fun h8 => ?_⟩
    have h9 := h7 _ (mem_ball_zero_iff.2 h8)
    rw [((X.𝓕.𝔅.𝒟 c).chart z).left_inv hs.1] at h9
    exact h9 hsK
  choose ε hε h1 using h1
  have h2 : ∀ (c : X.I) (z : nodalPts (X.Y c)), ∀ᶠ x : X.Sp 0 in 𝓝 X.center, ‖(gluePar x.1 c).at' z‖ < ε c z * ε c (partner z) := fun c z => by
    have t0 : Tendsto (fun x : X.Sp 0 => x.1) (𝓝 X.center) (𝓝 X.center.1) := continuous_fst.continuousAt
    have t1 := (tendsto_gluePar (mem_glueDom X.center_mem) c).comp t0
    have t2 : Tendsto (fun x : X.Sp 0 => (gluePar x.1 c).at' z) (𝓝 X.center) (𝓝 ((gluePar X.center.1 c).at' z)) := ((continuous_apply _).comp continuous_subtype_val).continuousAt.tendsto.comp t1
    have t3 : (gluePar X.center.1 c).at' z = 0 := by
      have h := X.toFam.gluePar_center_zero
      change (gluePar X.toFam.center.1 c).at' z = 0
      rw [h]; rfl
    rw [t3] at t2
    have t4 := t2.norm
    rw [norm_zero] at t4
    exact t4.eventually_lt_const (mul_pos (hε c z) (hε c _))
  have h3 : ∀ᶠ x : X.Sp 0 in 𝓝 X.center, ∀ (c : X.I) (z : nodalPts (X.Y c)), ‖(gluePar x.1 c).at' z‖ < ε c z * ε c (partner z) :=
    eventually_all.2 fun c => by
      have := (finite_nodalPts (X.Y c)).to_subtype
      exact eventually_all.2 fun z => h2 c z
  filter_upwards [h3] with x h4 y hy y' hy' hd hd' h
  rcases (MultiDisks.proj_eq_iff _ hd hd').1 h with h5 | ⟨c, z, s, s', rfl, rfl, h0, h5, h6, h7⟩
  · exact h5
  · exfalso
    have h8 := mul_le_mul (h1 c z s h5 hy) (h1 c _ s' h6 hy') (hε c _).le (norm_nonneg _)
    rw [← norm_mul, h7] at h8
    exact absurd (h4 c z) h8.not_gt

end Inj

/-! ## 2. Tests indexed by a finite set -/

/-- **Tests indexed by a finite set**, for compact sets in the disjoint union of the surfaces. -/
theorem Perturbation.exists_nearTest {K : Type} {Z : K → NodedSurface} {S : NodedSurface} {N : ∀ b, Set (Z b).S} {r : ∀ b, (Z b).S → S.S → Prop} {ι : Type} [Finite ι] (C : ι → Set (Σ b, (Z b).S)) (V : ι → Set S.S)
    (hC : ∀ i, IsCompact (C i)) (hN : ∀ i, ∀ y ∈ C i, y.2 ∉ N y.1) (hV : ∀ i, IsOpen (V i)) (hr : ∀ i, ∀ y ∈ C i, ∀ s, r y.1 y.2 s → s ∈ V i) :
    ∃ 𝒩 : NearTest Z S N r, ∀ P : (Σ b, (Z b).S) → Set S.S → Prop, (∀ b j, ∀ y ∈ 𝒩.C b j, P ⟨b, y⟩ (𝒩.V b j)) → ∀ i, ∀ y ∈ C i, P y (V i) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨⟨fun _ => m, fun b j => {y : (Z b).S | (⟨b, y⟩ : Σ b, (Z b).S) ∈ C (e.symm j)}, fun _ j => V (e.symm j), fun b j => (IsClosedEmbedding.sigmaMk (σ := fun b => (Z b).S) (i := b)).isCompact_preimage (hC (e.symm j)), fun b j y hy => hN (e.symm j) ⟨b, y⟩ hy, fun _ _ => hV _, fun b j y hy s hs => hr (e.symm j) ⟨b, y⟩ hy s hs⟩, fun P h i y hy => ?_⟩
  have h1 := h y.1 (e i) y.2 (by change _ ∈ C (e.symm (e i)); rw [e.symm_apply_apply]; exact hy)
  change P y (V (e.symm (e i))) at h1
  rwa [e.symm_apply_apply] at h1

/-! ## 3. The place of a piece -/

section Place

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))

/-- **The inclusion of the surface of `X_b` into the surface of `X`.** -/
def placeOf (e : Σ b, (NodedSurface.sigma (Xb b).Y).S) : (NodedSurface.sigma X.Y).S := (readIso Φ).φ.symm.φ (ptAt Φb e.1 e.2)

theorem readIso_placeOf (e : Σ b, (NodedSurface.sigma (Xb b).Y).S) : (readIso Φ).φ.φ (placeOf Φ Φb e) = ptAt Φb e.1 e.2 := (readIso Φ).φ.φ_symm_apply _

theorem placeOf_injective : Injective (placeOf Φ Φb) := fun _ _ h => ptAt_injective Φb ((readIso Φ).φ.symm.φ.injective h)

theorem isOpenEmbedding_placeOf : IsOpenEmbedding (placeOf Φ Φb) := by
  have h1 : ∀ b, ∀ y, map (placeOf Φ Φb) (𝓝 ⟨b, y⟩) = 𝓝 (placeOf Φ Φb ⟨b, y⟩) := fun b y => by
    obtain ⟨Ξ, h⟩ := exists_centreIso Φb b
    have h2 : (fun y => placeOf Φ Φb ⟨b, y⟩) = fun y => (readIso Φ).φ.symm.φ (p.pieceIncl b (Ξ.φ.φ y)) := funext fun y => congrArg _ (h y)
    have h3 : IsOpenEmbedding fun y => placeOf Φ Φb ⟨b, y⟩ := by
      rw [h2]
      exact (readIso Φ).φ.symm.φ.toHomeomorph.isOpenEmbedding.comp ((p.agree_piece b).emb.emb.comp Ξ.φ.φ.toHomeomorph.isOpenEmbedding)
    have h4 := (IsOpenEmbedding.sigmaMk (σ := fun b => (NodedSurface.sigma (Xb b).Y).S) (i := b)).map_nhds_eq y
    rw [← h4, Filter.map_map]
    exact h3.map_nhds_eq y
  exact .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun ⟨b, y⟩ => (h1 b y).le) (placeOf_injective Φ Φb) (isOpenMap_iff_nhds_le.2 fun ⟨b, y⟩ => (h1 b y).ge)

/-- The relation of the tests is the graph of the inclusion. -/
theorem pieceRel_iff (b : p.floorPieces) (y : (NodedSurface.sigma (Xb b).Y).S) (s : (NodedSurface.sigma X.Y).S) : pieceRel Φ Φb b y s ↔ s = placeOf Φ Φb ⟨b, y⟩ := by
  have h1 : pieceRel Φ Φb b y s ↔ X.pr X.center s = Φ.φ.φ (ptAt Φb b y) := Iff.rfl
  rw [h1, ← apply_readIso Φ, ← readIso_placeOf Φ Φb ⟨b, y⟩]
  exact ⟨fun h => (readIso Φ).φ.φ.injective (Φ.φ.φ.injective h), fun h => by rw [h]⟩

/-- Points which are neither punctures nor nodal points go to such points. -/
theorem placeOf_notMem {b : p.floorPieces} {y : (NodedSurface.sigma (Xb b).Y).S} (h : y ∉ (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) : placeOf Φ Φb ⟨b, y⟩ ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := by
  have h1 : ptAt Φb b y ∉ p.data.punct := by
    rintro (h1 | h1)
    · exact h (Or.inl (Or.inl (Or.inl ((mem_posAll_ptAt Φb b y).1 h1))))
    · exact h (Or.inl (Or.inr (Or.inl ((mem_negAll_ptAt Φb b y).1 h1))))
  have h2 : ptAt Φb b y ∉ p.dom.nodalPts := by
    rintro ⟨e, he, h2⟩
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 h2
    rcases p.isBuilding.floor_node _ _ he with h3 | h3 | h3
    · obtain ⟨Ξ, h4⟩ := exists_centreIso Φb b
      rw [h4] at he h3
      obtain ⟨y', rfl⟩ := (p.agree_piece b).node_mem _ _ ⟨he, h3⟩
      obtain ⟨y', rfl⟩ := Ξ.φ.surjective y'
      exact h (Or.inr ⟨_, (Ξ.φ.mem_nodes_iff _ _).1 (((p.agree_piece b).nodes _ _).1 he), Sym2.mem_mk_left _ _⟩)
    · exact h1 (Or.inl (Or.inr ⟨_, h3⟩))
    · exact h1 (Or.inr (Or.inr ⟨_, h3⟩))
  rintro (h3 | h3)
  · refine h1 ?_
    rw [← readIso_placeOf Φ Φb ⟨b, y⟩]
    exact ((readIso Φ).mem_punct _).2 h3
  · refine h2 ?_
    rw [← readIso_placeOf Φ Φb ⟨b, y⟩]
    exact ((readIso Φ).nodal_iff _).2 h3

/-! ## 4. Thin sets -/

instance : Finite (chartEnds Xb) := by
  have h : chartEnds Xb ⊆ ⋃ b, Sigma.mk b '' ((Xb b).B.neg ∪ (Xb b).B.pos) := fun e he => mem_iUnion.2 ⟨e.1, e.2, he, rfl⟩
  exact ((finite_iUnion fun b => ((Xb b).hB.finite_neg.union (Xb b).hB.finite_pos).image _).subset h).to_subtype

/-- The point of the chart `X_b` with the coordinate `ζ` at the end `e`. -/
def diskPt (e : chartEnds Xb) (ζ : ℂ) : Σ b, (NodedSurface.sigma (Xb b).Y).S := ⟨e.1.1, ((Xb e.1.1).𝓕.𝔅.free e.1.2 (chartEnds_mem e)).symm ζ⟩

theorem continuousOn_diskPt (e : chartEnds Xb) : ContinuousOn (diskPt e) (closedBall 0 1) :=
  continuous_sigmaMk.comp_continuousOn (((Xb e.1.1).𝓕.𝔅.free e.1.2 (chartEnds_mem e)).continuousOn_symm.mono ((Xb e.1.1).𝓕.𝔅.free_target _ _))

theorem isOpen_diskPt (e : chartEnds Xb) {U : Set ℂ} (hU : U ⊆ closedBall 0 1) (ho : IsOpen U) : IsOpen (diskPt e '' U) := by
  have h1 := ((Xb e.1.1).𝓕.𝔅.free e.1.2 (chartEnds_mem e)).isOpen_image_symm_of_subset_target ho (hU.trans ((Xb e.1.1).𝓕.𝔅.free_target _ _))
  have h2 := isOpenMap_sigmaMk (σ := fun b => (NodedSurface.sigma (Xb b).Y).S) (i := e.1.1) _ h1
  rwa [image_image] at h2

/-- The discs are disjoint, and the coordinates are injective. -/
theorem diskPt_injective {e e' : chartEnds Xb} {ζ ζ' : ℂ} (h1 : ‖ζ‖ ≤ 1) (h1' : ‖ζ'‖ ≤ 1) (h : diskPt e ζ = diskPt e' ζ') : e = e' ∧ ζ = ζ' := by
  obtain ⟨⟨b, z⟩, hz⟩ := e
  obtain ⟨⟨b', z'⟩, hz'⟩ := e'
  have hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos := hz
  have hz' : z' ∈ (Xb b').B.neg ∪ (Xb b').B.pos := hz'
  obtain rfl : b = b' := congrArg Sigma.fst h
  have h2 : ((Xb b).𝓕.𝔅.free z hz).symm ζ = ((Xb b).𝓕.𝔅.free z' hz').symm ζ' := eq_of_heq (Sigma.mk.inj h).2
  obtain rfl : z = z' := by
    by_contra hne
    exact disjoint_left.1 ((Xb b).𝓕.𝔅.free_disjoint z hz z' hz' hne) ⟨ζ, mem_closedBall_zero_iff.2 h1, rfl⟩ ⟨ζ', mem_closedBall_zero_iff.2 h1', h2.symm⟩
  have h3 := (free_symm_mem hz h1).2
  rw [h2, (free_symm_mem hz h1').2] at h3
  exact ⟨rfl, h3.symm⟩

/-- The points of the punctured disc are neither punctures nor nodal points. -/
theorem diskPt_notMem (e : chartEnds Xb) {ζ : ℂ} (h1 : ‖ζ‖ < 1) (h0 : ζ ≠ 0) : (diskPt e ζ).2 ∉ (Xb e.1.1).B.punct ∪ (NodedSurface.sigma (Xb e.1.1).Y).nodalPts :=
  (core_free (chartEnds_mem e) (isCompact_singleton (x := ζ)) fun w hw => by rw [mem_singleton_iff.1 hw]; exact ⟨h1, h0⟩).2 _ ⟨ζ, rfl, rfl⟩

theorem isPreconnected_annulus {a b : ℝ} (ha : 0 ≤ a) : IsPreconnected {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b} := by
  have e1 : {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b} = (fun z : ℝ × ℝ => (z.1 : ℂ) * Complex.exp (z.2 * Complex.I)) '' (Ioo a b ×ˢ univ) := by
    ext w
    constructor
    · intro hw
      exact ⟨(‖w‖, w.arg), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
    · rintro ⟨⟨s, t⟩, ⟨h1, -⟩, rfl⟩
      have h3 : ‖(s : ℂ) * Complex.exp (t * Complex.I)‖ = s := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (ha.trans h1.1.le)]
      change a < ‖_‖ ∧ ‖_‖ < b
      rw [h3]; exact h1
  rw [e1]
  exact ((convex_Ioo _ _).prod convex_univ).isPreconnected.image _ (by fun_prop)

/-- The thin set around the circle of radius `t₀ 5^i` at the end `e`. -/
def thinSet (σ : ℝ) (i : ℕ) (e : chartEnds Xb) : Set (NodedSurface.sigma X.Y).S := (fun ζ => placeOf Φ Φb (diskPt e ζ)) '' {ζ | baseRad σ * 5 ^ i / 2 < ‖ζ‖ ∧ ‖ζ‖ < 2 * (baseRad σ * 5 ^ i)}

theorem baseRad_le {σ : ℝ} (hσ : 0 ≤ σ) {i : ℕ} (hi : i ≤ 4) : 2 * (baseRad σ * 5 ^ i) < 1 := by
  have h1 : baseRad σ ≤ 1 / 12500 := by
    unfold baseRad
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have := Real.one_le_exp hσ
    nlinarith
  have h2 : (5 : ℝ) ^ i ≤ 5 ^ 4 := pow_le_pow_right₀ (by norm_num) hi
  have h3 := baseRad_pos σ
  have h4 : baseRad σ * 5 ^ i ≤ 1 / 12500 * 5 ^ 4 := mul_le_mul h1 h2 (by positivity) (by norm_num)
  norm_num at h4 ⊢; linarith

variable {Φ Φb} {ρ : EndStraightening H}

/-- **Thin sets around the ends**: for a suitable test and `x` near the centre, every decomposition near the identity carries the circles around the ends into the images of the sets `thinSet`. -/
theorem exists_thin {σ : ℝ} (hσ : 0 ≤ σ) : ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (L : ℝ) (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O)
    (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (db : p.floorPieces → DiscFam δ) (D : Decomposition ρ L db β α), D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ →
      IsThin (T := (X.glued x hx).dom.S) (fun i e => X.pr x '' thinSet Φ Φb σ i e) (fun y => Ψ₀.φ.φ (D.Θ y)) (endPt Ψ) (baseRad σ) := by
  have ht := baseRad_pos σ
  have hr : ∀ i : ℕ, 0 < baseRad σ * 5 ^ i := fun i => mul_pos ht (by positivity)
  have hP := isOpenEmbedding_placeOf Φ Φb
  -- the closed annuli
  set A : Fin 5 × chartEnds Xb → Set ℂ := fun i => {ζ | baseRad σ * 5 ^ (i.1 : ℕ) / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 * (baseRad σ * 5 ^ (i.1 : ℕ))} with hA
  have hAc : ∀ i, IsCompact (A i) := fun i => (isCompact_closedBall (0 : ℂ) (2 * (baseRad σ * 5 ^ (i.1 : ℕ)))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun ζ h => mem_closedBall_zero_iff.2 h.2
  have hA1 : ∀ i, ∀ ζ ∈ A i, ‖ζ‖ < 1 ∧ ζ ≠ 0 := fun i ζ h => ⟨h.2.trans_lt (baseRad_le hσ (by have := i.1.2; omega)), fun h0 => by
    have := h.1; rw [h0, norm_zero] at this; have := hr i.1; linarith⟩
  set K : Set (NodedSurface.sigma X.Y).S := ⋃ i, (fun ζ => placeOf Φ Φb (diskPt i.2 ζ)) '' A i with hK
  have hKc : IsCompact K := isCompact_iUnion fun i => (hAc i).image_of_continuousOn (hP.continuous.comp_continuousOn ((continuousOn_diskPt i.2).mono fun ζ h => mem_closedBall_zero_iff.2 (hA1 i ζ h).1.le))
  have hKn : ∀ y ∈ K, y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := fun y hy => by
    obtain ⟨i, ζ, h, rfl⟩ := mem_iUnion.1 hy
    exact placeOf_notMem Φ Φb (diskPt_notMem i.2 (hA1 i ζ h).1 (hA1 i ζ h).2)
  have hsub : ∀ i ≤ 4, ∀ e, thinSet Φ Φb σ i e ⊆ K := fun i hi e => by
    rintro _ ⟨ζ, h, rfl⟩
    exact mem_iUnion.2 ⟨(⟨i, by omega⟩, e), ζ, ⟨h.1.le, h.2.le⟩, rfl⟩
  -- the tests
  obtain ⟨𝒩, h𝒩⟩ := exists_nearTest (Z := fun b => NodedSurface.sigma (Xb b).Y) (S := NodedSurface.sigma X.Y) (N := fun b => (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) (r := pieceRel Φ Φb)
    (fun i : Fin 5 × chartEnds Xb => diskPt i.2 '' sphere 0 (baseRad σ * 5 ^ (i.1 : ℕ))) (fun i => thinSet Φ Φb σ i.1 i.2)
    (fun i => (isCompact_sphere _ _).image_of_continuousOn ((continuousOn_diskPt i.2).mono fun ζ h => mem_closedBall_zero_iff.2 (by
      have h1 := baseRad_le hσ (i := i.1) (by have := i.1.2; omega)
      have h2 := hr i.1
      rw [mem_sphere_zero_iff_norm.1 h]; linarith)))
    (by
      rintro i _ ⟨ζ, h, rfl⟩
      have h1 := baseRad_le hσ (i := i.1) (by have := i.1.2; omega)
      have h2 := hr i.1
      rw [mem_sphere_zero_iff_norm] at h
      exact diskPt_notMem i.2 (by rw [h]; linarith) fun h0 => by rw [h0, norm_zero] at h; linarith)
    (fun i => by
      have h1 : IsOpen {ζ : ℂ | baseRad σ * 5 ^ (i.1 : ℕ) / 2 < ‖ζ‖ ∧ ‖ζ‖ < 2 * (baseRad σ * 5 ^ (i.1 : ℕ))} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have h2 := hP.isOpenMap _ (isOpen_diskPt i.2 (fun ζ h => mem_closedBall_zero_iff.2 (h.2.le.trans (baseRad_le hσ (by have := i.1.2; omega)).le)) h1)
      rwa [image_image] at h2)
    (by
      rintro i _ ⟨ζ, h, rfl⟩ s hs
      have h2 := hr i.1
      rw [mem_sphere_zero_iff_norm] at h
      rw [(pieceRel_iff Φ Φb _ _ _).1 hs]
      exact ⟨ζ, ⟨by rw [h]; linarith, by rw [h]; linarith⟩, rfl⟩)
  refine ⟨𝒩, ?_⟩
  filter_upwards [visible_center (X := X) ⟨hKc, hKn⟩, eventually_injOn X hKc fun y hy h => hKn y hy (Or.inr h)] with x h1 h2 hx L α Ψ₀ q hq β Ψ db D hD
  have hd : ∀ y ∈ K, y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) := fun y hy => (h1 hx y hy).1
  refine ⟨fun i hi e => ?_, ?_, ?_⟩
  · have h3 : IsPreconnected (thinSet Φ Φb σ i e) := (isPreconnected_annulus (by have := hr i; linarith)).image _
      (hP.continuous.comp_continuousOn ((continuousOn_diskPt e).mono fun ζ h => mem_closedBall_zero_iff.2 (h.2.le.trans (baseRad_le hσ hi).le)))
    exact h3.image _ fun y hy => (MultiDisks.continuousAt_proj _ (hd y (hsub i hi e hy))).continuousWithinAt
  · rintro i hi i' hi' e e' ⟨_, ⟨y, hy, rfl⟩, ⟨y', hy', h3⟩⟩
    have h4 := h2 y' (hsub i' hi' e' hy') y (hsub i hi e hy) (hd _ (hsub i' hi' e' hy')) (hd _ (hsub i hi e hy)) h3
    obtain ⟨ζ, a1, rfl⟩ := hy
    obtain ⟨ζ', a2, rfl⟩ := hy'
    obtain ⟨rfl, rfl⟩ := diskPt_injective (a2.2.le.trans (baseRad_le hσ hi').le) (a1.2.le.trans (baseRad_le hσ hi).le) (placeOf_injective Φ Φb h4)
    refine ⟨?_, rfl⟩
    have key : ∀ i i' : ℕ, ∀ t : ℝ, baseRad σ * 5 ^ i / 2 < t → t < 2 * (baseRad σ * 5 ^ i') → i ≤ i' := fun i i' t b1 b2 => by
      by_contra h
      have b3 : (5 : ℝ) ^ (i' + 1) ≤ 5 ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
      have b4 := mul_le_mul_of_nonneg_left b3 ht.le
      have b5 := hr i'
      rw [pow_succ] at b4
      nlinarith
    exact le_antisymm (key _ _ _ a1.1 a2.2) (key _ _ _ a2.1 a1.2)
  · intro i hi e ζ hζ
    obtain ⟨s, h3, h4⟩ := h𝒩 (fun y V => ∃ s ∈ V, Ψ₀.φ.φ (D.Θ ⟨y.1, (Ψ y.1).φ.symm.φ ((Xb y.1).pr (q y.1) y.2)⟩) = X.pr x s) hD (⟨i, by omega⟩, e) _ ⟨ζ, mem_sphere_zero_iff_norm.2 hζ, rfl⟩
    exact ⟨s, h3, h4.symm⟩

end Place

end SFT
