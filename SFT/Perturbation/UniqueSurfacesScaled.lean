import SFT.Perturbation.UniqueSurfacesPieceMap
import SFT.Perturbation.UniqueSurfacesCutDiscs
import SFT.Perturbation.UniqueSurfacesDisc

/-!
# The discs of a decomposition as discs at the cut pairs

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 2.

* `holInCharts_member`: the disc at a free puncture in a member of a family, as a holomorphic map.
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

section Member

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {P F₀ : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F₀)

/-- The projection to the member `o`, as a map on the disjoint union. -/
def BuildingFamily.prAt (o : 𝓕.T.Par) (y : (NodedSurface.sigma Y).S) : (multi (𝓕.T.member o)).S := 𝓕.T.pr o y.1 y.2

theorem BuildingFamily.free_core (o : 𝓕.T.Par) {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.neg ∪ B.pos) {w : ℂ} (hw : ‖w‖ ≤ 1) : (𝓕.𝔅.free z hz).symm w ∈ 𝓕.T.discs.core (𝓕.T.plumb o) :=
  MultiDisks.subset_core_of_disjoint (𝒟 := 𝓕.T.discs) (A := (𝓕.𝔅.free z hz).symm '' closedBall 0 1) (fun c => by
    have h := 𝓕.𝔅.free_nodal z hz c
    rw [𝓕.discs c] at h; exact h) (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hw))

/-- **The disc at a free puncture in the member**, a holomorphic map of the unit disc. -/
theorem BuildingFamily.holInCharts_member (o : 𝓕.T.Par) {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.neg ∪ B.pos) {Z : NodedSurface} (θ : (multi (𝓕.T.member o)).Iso Z) :
    InjOn (fun w => θ.φ (𝓕.prAt o ((𝓕.𝔅.free z hz).symm w))) (ball 0 1) ∧ ∀ w ∈ ball (0 : ℂ) 1, HolInCharts Z (fun w => θ.φ (𝓕.prAt o ((𝓕.𝔅.free z hz).symm w))) w := by
  have ht : ∀ w ∈ ball (0 : ℂ) 1, w ∈ (𝓕.𝔅.free z hz).target := fun w hw => 𝓕.𝔅.free_target z hz (ball_subset_closedBall hw)
  refine ⟨fun w hw w' hw' h => ?_, fun w hw => ?_⟩
  · have h1 := MultiDisks.injOn_core (𝒟 := 𝓕.T.discs) (𝓕.T.agrees o) (𝓕.free_core o hz (mem_ball_zero_iff.1 hw).le) (𝓕.free_core o hz (mem_ball_zero_iff.1 hw').le) (θ.φ.injective h)
    exact (𝓕.𝔅.free z hz).symm.injOn (ht w hw) (ht w' hw') h1
  · refine holInCharts_symm (𝓕.𝔅.free_hol z hz) (ht w hw) (f := fun y => θ.φ (𝓕.prAt o y)) ?_
    set y := (𝓕.𝔅.free z hz).symm w with hy
    obtain ⟨A, h1, h2⟩ := intertwines_proj_multi (𝒟' := 𝓕.T.discs) (𝓕.T.agrees o) (MultiDisks.core_subset_dom (𝓕.free_core o hz (mem_ball_zero_iff.1 hw).le))
    obtain ⟨A', h3, h4⟩ := (isLocalHolIso_iso θ (𝓕.prAt o y)).hol.self_of_nhds
    refine ⟨A'.comp A, h3.comp y h1, fun v => ?_⟩
    have h5 : ((𝓕.S.G y.1).𝔡.j (o y.1).1.2).J y.2 = (Y y.1).j.J y.2 := 𝓕.free_agrees z hz y.1 y.2 ⟨w, ball_subset_closedBall hw, rfl⟩ _ ((𝓕.T.F y.1).v_mem (o y.1))
    have h6 := h2 v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← h4]
    exact (congrArg (fun J : E2 →L[ℝ] E2 => A' (A (J v))) h5.symm).trans (congrArg A' h6)

end Member

/-- **A disc lies on one surface** of a disjoint union. -/
theorem fst_eq_of_disc {I : Type} [Finite I] {Y : I → NodalSurface 0} {Z : NodedSurface} (θ : (NodedSurface.sigma Y).Iso Z) {φ : OpenPartialHomeomorph Z.S ℂ} (ht : ball (0 : ℂ) 1 ⊆ φ.target) {s s₀ : Z.S} (hs : s ∈ φ.source) (hs1 : ‖φ s‖ < 1)
    (h₀ : s₀ ∈ φ.source) (h0 : φ s₀ = 0) : (θ.φ.symm s).1 = (θ.φ.symm s₀).1 := by
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have hc : Continuous fun y : (NodedSurface.sigma Y).S => y.1 := continuous_sigma fun c => continuous_const
  have hf : ContinuousOn (fun z : ℂ => (θ.φ.symm (φ.symm z)).1) (ball 0 1) := (hc.comp θ.φ.symm.continuous).comp_continuousOn (φ.continuousOn_symm.mono ht)
  have h3 : (θ.φ.symm (φ.symm (φ s))).1 = (θ.φ.symm (φ.symm 0)).1 := (convex_ball (0 : ℂ) 1).isPreconnected.constant hf (mem_ball_zero_iff.2 hs1) (mem_ball_self one_pos)
  rwa [φ.left_inv hs, ← h0, φ.left_inv h₀] at h3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {ρ : EndStraightening H} {L : ℝ} {d : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
  {Λ₀ : Type} [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] [FiniteDimensional ℝ Λ₀]
  {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O}

/-- **The coordinates of the decomposition at the ends** are `υ_e M ζ exp G_e(λ, ζ)` with `|υ_e| = 1`, in the coordinate `ζ` of the chart `X_b`. -/
def Decomposition.HasGerm (𝔡 : Decomposition ρ L d β α) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (M : ℝ) (G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ) (l : Λ₀) (υ : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → ℂ) : Prop :=
  (∀ e, ‖υ e‖ = 1) ∧ ∀ e : chartEnds Xb, ∀ᶠ ζ in 𝓝 (0 : ℂ), 𝔡.φ (endAt Ψ e) (endPt Ψ e ζ).2 = υ e.1 * M * (ζ * Complex.exp (G e.1 (l, ζ)))

namespace JoinedFamily

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} (𝓙 : JoinedFamily D)

/-- **The disc at a cut pair in the piece**: the point with the coordinate `w` at the end lies on the same surface, and its image in `W_i` has the coordinate `w` at the nodal point. -/
theorem exists_free_symm {i : D.I₀} {k : 𝓙.Idx i} {z₀ : (𝓙.surf i k).S} (he : (⟨k.c, z₀⟩ : (NodedSurface.sigma (Xb k.b).Y).S) ∈ (Xb k.b).B.neg ∪ (Xb k.b).B.pos) {x : nodalPts (D.W i)} (hx : 𝓙.cutMap i ⟨k, z₀⟩ = x.1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ y' : ((Xb k.b).Y k.c).S, ((𝓙.𝓕' k.b).𝔅.free ⟨k.c, z₀⟩ he).symm w = ⟨k.c, y'⟩ ∧ 𝓙.cutMap i ⟨k, y'⟩ = (𝓙.𝓕.S.G i).𝒟.pt x w := by
  have h1 := (pieceChart_free_symm (𝓙.𝓕' k.b).𝔅 he (mem_closedBall_zero_iff.2 hw)).2
  refine ⟨_, h1.symm, ?_⟩
  have h2 := 𝓙.restr k.b ⟨k.c, z₀⟩ (Or.inl (he.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))) w (mem_closedBall_zero_iff.2 hw)
  rw [𝓙.cutMap_spec, hx, 𝓙.chart_eq, BuildingDisks.chart_free he, ← h1] at h2
  exact sigma_mk_injective (β := fun c => (D.W c).S) ((𝓙.cutMap_spec i k _).symm.trans (h2.trans (sigmaChart_symm (Y := D.W) i _ w)))

/-- **The surfaces of the members, in the disjoint union of the surfaces of the `β_b`.** -/
def place {o' : ∀ b, (𝓙.𝓕' b).T.Par} (θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (o' b))).Iso (β b).dom) (i : D.I₀) (y : (NodedSurface.sigma fun k : 𝓙.Idx i => ((𝓙.𝓕' k.b).T.member (o' k.b) k.c).X).S) : Σ b, (β b).dom.S :=
  ⟨y.1.b, (θ y.1.b).φ ⟨y.1.c, y.2⟩⟩

theorem place_idx {o' : ∀ b, (𝓙.𝓕' b).T.Par} (θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (o' b))).Iso (β b).dom) {i i' : D.I₀} {y : (NodedSurface.sigma fun k : 𝓙.Idx i => ((𝓙.𝓕' k.b).T.member (o' k.b) k.c).X).S}
    {y' : (NodedSurface.sigma fun k : 𝓙.Idx i' => ((𝓙.𝓕' k.b).T.member (o' k.b) k.c).X).S} (h : 𝓙.place θ i y = 𝓙.place θ i' y') : i = i' := by
  obtain ⟨⟨b, c, h1⟩, y⟩ := y
  obtain ⟨⟨b', c', h1'⟩, y'⟩ := y'
  obtain rfl : b = b' := congrArg Sigma.fst h
  have h2 : (⟨c, y⟩ : (multi ((𝓙.𝓕' b).T.member (o' b))).S) = ⟨c', y'⟩ := (θ b).φ.injective (eq_of_heq (Sigma.mk.inj h).2)
  have h3 : c = c' := congrArg Sigma.fst h2
  rw [← h1, ← h1', h3]

theorem place_injective {o' : ∀ b, (𝓙.𝓕' b).T.Par} (θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (o' b))).Iso (β b).dom) (i : D.I₀) : Injective (𝓙.place θ i) := by
  rintro ⟨⟨b, c, h1⟩, y⟩ ⟨⟨b', c', h1'⟩, y'⟩ h
  obtain rfl : b = b' := congrArg Sigma.fst h
  have h2 : (⟨c, y⟩ : (multi ((𝓙.𝓕' b).T.member (o' b))).S) = ⟨c', y'⟩ := (θ b).φ.injective (eq_of_heq (Sigma.mk.inj h).2)
  obtain rfl : c = c' := congrArg Sigma.fst h2
  exact congrArg (Sigma.mk _) (eq_of_heq (Sigma.mk.inj h2).2)

/-- The surfaces of the members fill the surfaces of the `β_b`. -/
theorem exists_place {o' : ∀ b, (𝓙.𝓕' b).T.Par} (θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (o' b))).Iso (β b).dom) (s : Σ b, (β b).dom.S) : ∃ i y, 𝓙.place θ i y = s := by
  obtain ⟨b, s⟩ := s
  obtain ⟨⟨c, y⟩, rfl⟩ := (θ b).φ.surjective s
  exact ⟨(𝓙.𝔭 b).κ c, ⟨⟨b, c, rfl⟩, y⟩, rfl⟩

variable (tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b))

/-- The disc of the family at the end `z`, in the surface of `β_b`. -/
def endMap {o' : ∀ b, (𝓙.𝓕' b).T.Par} (θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (o' b))).Iso (β b).dom) (e : chartEnds Xb) (w : ℂ) : (β e.1.1).dom.S :=
  (θ e.1.1).φ ((𝓙.𝓕' e.1.1).prAt (o' e.1.1) (((𝓙.𝓕' e.1.1).𝔅.free e.1.2 e.2).symm w))

/-- The coordinate change at the end `e`, for the parameter of `q_b`. -/
def endChange (q : ∀ b, (Xb b).Sp 0) (e : chartEnds Xb) (ζ : ℂ) : ℂ := (tr e.1.1).f e.1.2 ((Xb e.1.1).𝓕.famPar (q e.1.1) e.1.2.1, ζ)

theorem endMap_eq {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {o' : ∀ b, (𝓙.𝓕' b).T.Par} {θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (o' b))).Iso (β b).dom} (e : chartEnds Xb)
    (hθ : (tr e.1.1).IsPieceMap (q e.1.1) (o' e.1.1) (fun y => (Ψ e.1.1).φ.symm.φ ((Xb e.1.1).pr (q e.1.1) y)) (θ e.1.1)) : ∀ᶠ ζ in 𝓝 (0 : ℂ), 𝓙.endMap θ e ζ = (endPt Ψ e (𝓙.endChange tr q e ζ)).2 := by
  filter_upwards [hθ.ends e.1.2 e.2] with ζ ⟨y', a1, a2⟩
  have h : 𝓙.endMap θ e ζ = (θ e.1.1).φ ((𝓙.𝓕' e.1.1).T.pr (o' e.1.1) e.1.2.1 y') := congrArg (fun y => (θ e.1.1).φ ((𝓙.𝓕' e.1.1).prAt (o' e.1.1) y)) a1
  exact h.trans a2.symm

/-- **The disc of the decomposition at an end is the set `M |g| < 1`**, and its coordinate is `υ M g`; `g` is the coordinate of the cut pair. -/
theorem disc_end (𝔡 : Decomposition ρ L d β α) {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {o' : ∀ b, (𝓙.𝓕' b).T.Par} {θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (o' b))).Iso (β b).dom} (e : chartEnds Xb)
    (hθ : (tr e.1.1).IsPieceMap (q e.1.1) (o' e.1.1) (fun y => (Ψ e.1.1).φ.symm.φ ((Xb e.1.1).pr (q e.1.1) y)) (θ e.1.1)) {M : ℝ} (hM : 0 < M) {υ : ℂ} (hυ : ‖υ‖ = 1) {γ : ℂ → ℂ} (hG : ∀ᶠ ζ in 𝓝 (0 : ℂ), 𝔡.φ (endAt Ψ e) (endPt Ψ e ζ).2 = υ * M * γ ζ)
    (hf : 𝓙.endChange tr q e 0 = 0 ∧ ContinuousAt (𝓙.endChange tr q e) 0) {g g' : ℂ → ℂ} (hg : ∀ᶠ ζ in 𝓝 (0 : ℂ), γ (𝓙.endChange tr q e ζ) = g ζ) (gg' : ∀ z, g (g' z) = z) (g'g : ∀ z, g' (g z) = z) (h0 : g' 0 = 0)
    (hs : ∀ ζ : ℂ, ‖ζ‖ < M⁻¹ → ‖g' ζ‖ < 1 ∧ DifferentiableAt ℂ g' ζ) :
    (∀ s ∈ (endDiscs 𝔡.φ).D (endAt Ψ e), ∃ w, ‖w‖ < 1 ∧ s = ⟨e.1.1, 𝓙.endMap θ e w⟩) ∧
      ∀ w, ‖w‖ < 1 → (((⟨e.1.1, 𝓙.endMap θ e w⟩ : Σ b, (β b).dom.S) ∈ (endDiscs 𝔡.φ).D (endAt Ψ e) ↔ M * ‖g w‖ < 1) ∧ (M * ‖g w‖ < 1 → (endDiscs 𝔡.φ).h (endAt Ψ e) ⟨e.1.1, 𝓙.endMap θ e w⟩ = υ * M * g w)) := by
  have hu : ‖υ * (M : ℂ)‖ = M := by rw [norm_mul, hυ, one_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
  have hu0 : υ * (M : ℂ) ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact hM)
  have hφ : (β e.1.1).dom.IsHolChart (𝔡.φ (endAt Ψ e)) (endAt Ψ e).2 := (𝔡.isDisc _ (endAt_mem Ψ e)).choose
  have ht : ball (0 : ℂ) 1 ⊆ (𝔡.φ (endAt Ψ e)).target := fun z hz => mem_target_of_isDiscs 𝔡.discs (endAt_mem Ψ e) (mem_ball_zero_iff.1 hz)
  have key := 𝓙.endMap_eq tr e hθ
  have h3 : 𝓙.endMap θ e 0 = (endAt Ψ e).2 := by
    rw [key.self_of_nhds, hf.1]; exact eq_of_heq (Sigma.mk.inj (endPt_zero Ψ e)).2
  have t : Tendsto (𝓙.endChange tr q e) (𝓝 0) (𝓝 0) := by
    have := hf.2.tendsto; rwa [hf.1] at this
  have h4 : ∀ᶠ w in 𝓝 (0 : ℂ), 𝔡.φ (endAt Ψ e) (𝓙.endMap θ e w) = υ * M * g w := by
    filter_upwards [key, t.eventually hG, hg] with ζ a1 a2 a3
    rw [a1, a2, a3]
  obtain ⟨k0, k0'⟩ := (𝓙.𝓕' e.1.1).holInCharts_member (o' e.1.1) e.2 (θ e.1.1)
  obtain ⟨k1, k2⟩ := disc_match hφ ht (k := 𝓙.endMap θ e) k0 k0' h3 hu0 gg' g'g h0 (fun η hη => hs _ (by rw [norm_div, hu, div_eq_mul_inv]; exact mul_lt_of_lt_one_left (inv_pos.2 hM) hη)) h4
  rw [hu] at k2
  refine ⟨fun s h => ?_, fun w hw => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨y, rfl, a1, a2⟩ := exists_of_mem_endDiscs h
    obtain ⟨w, a3, a4⟩ := k1 y a1 a2
    exact ⟨w, a3, congrArg (Sigma.mk _) a4⟩
  · exact (mem_endDiscs (φ := 𝔡.φ) (e := endAt Ψ e)).trans (k2 w hw).1
  · exact (endDiscs_h 𝔡.φ (endAt Ψ e) _).trans ((k2 w hw).2 h)

/-- The projection of the pieces to the surfaces of the members. -/
abbrev cutProjMap (o' : ∀ b, (𝓙.𝓕' b).T.Par) (i : D.I₀) : (NodedSurface.sigma fun k : 𝓙.Idx i => (𝓙.piece i k).X).S → (NodedSurface.sigma fun k : 𝓙.Idx i => ((𝓙.𝓕' k.b).T.member (o' k.b) k.c).X).S :=
  MultiDisks.proj (fun k : 𝓙.Idx i => ((𝓙.𝓕' k.b).T.F k.c).𝒟) (fun k : 𝓙.Idx i => ((𝓙.𝓕' k.b).T.F k.c).c .exponential (o' k.b k.c)) (fun k : 𝓙.Idx i => ((𝓙.𝓕' k.b).T.F k.c).agreesOn (o' k.b k.c))

/-- The points of the disc at the nodal point `x`, in the surface of `β_b`. -/
theorem place_disc {o' : ∀ b, (𝓙.𝓕' b).T.Par} (θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (o' b))).Iso (β b).dom) {i : D.I₀} {k : 𝓙.Idx i} {z₀ : (𝓙.surf i k).S} (he : (⟨k.b, ⟨k.c, z₀⟩⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∈ chartEnds Xb)
    {x : nodalPts (D.W i)} (hx : 𝓙.cutMap i ⟨k, z₀⟩ = x.1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ P, 𝓙.cutMap i P = (𝓙.𝓕.S.G i).𝒟.pt x w ∧ 𝓙.place θ i (𝓙.cutProjMap o' i P) = ⟨k.b, 𝓙.endMap θ ⟨_, he⟩ w⟩ := by
  obtain ⟨y', h1, h2⟩ := 𝓙.exists_free_symm he hx hw
  refine ⟨⟨k, y'⟩, h2, congrArg (Sigma.mk k.b) ?_⟩
  exact (congrArg (fun y => (θ k.b).φ ((𝓙.𝓕' k.b).prAt (o' k.b) y)) h1).symm

set_option maxHeartbeats 1000000 in
/-- The disc at an end lies on the surface of the end. -/
theorem fst_of_mem_disc (𝔡 : Decomposition ρ L d β α) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) {o' : ∀ b, (𝓙.𝓕' b).T.Par} {θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (o' b))).Iso (β b).dom} (e : chartEnds Xb)
    (hθ : (tr e.1.1).IsPieceMap (q e.1.1) (o' e.1.1) (fun y => (Ψ e.1.1).φ.symm.φ ((Xb e.1.1).pr (q e.1.1) y)) (θ e.1.1)) {s : (β e.1.1).dom.S} (hs : (⟨e.1.1, s⟩ : Σ b, (β b).dom.S) ∈ (endDiscs 𝔡.φ).D (endAt Ψ e)) :
    ((θ e.1.1).φ.symm s).1 = e.1.2.1 := by
  have hφ : (β e.1.1).dom.IsHolChart (𝔡.φ (endAt Ψ e)) (endAt Ψ e).2 := (𝔡.isDisc _ (endAt_mem Ψ e)).choose
  obtain ⟨h1, h2⟩ := (mem_endDiscs (φ := 𝔡.φ) (e := endAt Ψ e)).1 hs
  refine (fst_eq_of_disc (θ e.1.1) (fun z hz => mem_target_of_isDiscs 𝔡.discs (endAt_mem Ψ e) (mem_ball_zero_iff.1 hz)) h1 h2 hφ.1 hφ.2.1).trans ?_
  obtain ⟨y', h6⟩ := hθ.comp e.1.2.1 e.1.2.2
  have h7 : (endAt Ψ e).2 = (θ e.1.1).φ ⟨e.1.2.1, y'⟩ := h6
  rw [h7]
  exact congrArg Sigma.fst ((θ e.1.1).φ.symm_apply_apply _)

end JoinedFamily

end SFT
