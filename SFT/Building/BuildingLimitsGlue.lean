import SFT.Building.GluedValues
import SFT.Building.BuildingLimits

/-!
# Glued buildings converge

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.3 and 10.1; the surfaces as in HWZ, *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, Appendix 5.2.

`S` is a building on the disjoint union of the noded surfaces `Y c`, with discs `𝔅`, and `x_n = (r_n, a_n, ũ_n)`, `x₀ = (r, a, ũ)` are data for the gluing of `S`. If `x_n → x₀`, then
the glued buildings of the `x_n` converge to the glued building of `x₀` in the sense of `BuildingLim`; here `r_{n,m} ≠ 0` is allowed where `r_m = 0`, so that floors break in the limit.

## Main definitions

* `IsLift`: lifts `q_n → p` to `S` of points `t_n` of the glued surfaces.
* **`GlueSeq`**: data `x_n → x₀` and almost complex structures `k_n → k₀`, such that the glued maps have values in the target.

## Main results

* `exists_isLift`: every sequence of points near a point of the limit has lifts.
* `GlueSeq.lift_map`, `GlueSeq.a_end`, `GlueSeq.u_end`: the limits of the glued maps off the punctures and near them.
* **`GlueSeq.exists_buildingLim`**: the glued buildings converge.
* `exists_glueSeq`, `exists_buildingLim_ellipsoid`: examples.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 1. The coordinates at the free punctures on the pieces -/

section Free

/-- The restriction of a chart of the disjoint union to the piece `c`. -/
def pieceChart (c : I) (φ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) : OpenPartialHomeomorph (Y c).S ℂ :=
  haveI := (Y c).nonempty
  (isOpenEmbedding_pieceMk c).toOpenPartialHomeomorph _ ≫ₕ φ

theorem pieceChart_apply (c : I) (φ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (p : (Y c).S) : pieceChart c φ p = φ ⟨c, p⟩ := rfl

theorem pieceChart_source (c : I) (φ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (p : (Y c).S) :
    p ∈ (pieceChart c φ).source ↔ (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ φ.source := by
  have := (Y c).nonempty
  rw [pieceChart, OpenPartialHomeomorph.trans_source]
  simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source, univ_inter]
  rfl

theorem pieceChart_isHolChart {c : I} {φ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} {p : (Y c).S} (h : (NodedSurface.sigma Y).IsHolChart φ ⟨c, p⟩) :
    P1soHolChart (Y c) (pieceChart c φ) := by
  have := (Y c).nonempty
  have h1 : (ofNodal (Y c)).IsHolChart (pieceChart c φ) p := by
    refine ⟨(pieceChart_source c φ p).2 h.1, h.2.1, fun q hq => ?_⟩
    obtain ⟨h2, h3⟩ := h.2.2 _ ((pieceChart_source c φ q).1 hq)
    have h4 := mfderiv_piece (f := φ) c (fun p => rfl) q
    refine ⟨(mdifferentiableAt_sigma_iff (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, ℂ))).1 h2, fun v => ?_⟩
    have h5 := h3 v
    rw [h4] at h5
    exact h5
  exact p1jc_holChart (X := Y c) h1

/-- **The coordinate at a free puncture**, on the open unit disc, as a chart of the piece. -/
theorem exists_freeChart (𝔅 : BuildingDisks B) {c : I} {p : (Y c).S} (hz : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos) :
    ∃ φ : OpenPartialHomeomorph (Y c).S ℂ, P1soHolChart (Y c) φ ∧ φ.target = ball 0 1 ∧ (∀ q, φ q = 𝔅.free _ hz ⟨c, q⟩) ∧
      (∀ q, q ∈ φ.source ↔ (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∈ (𝔅.free _ hz).source ∧ ‖𝔅.free _ hz ⟨c, q⟩‖ < 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1, (⟨c, φ.symm w⟩ : (NodedSurface.sigma Y).S) = (𝔅.free _ hz).symm w := by
  have := (Y c).nonempty
  set ψ := 𝔅.free _ hz with hψ
  have hh := 𝔅.free_hol _ hz
  have ht : ball (0 : ℂ) 1 ⊆ ψ.target := ball_subset_closedBall.trans (𝔅.free_target _ hz)
  have h0 : ψ.symm 0 = ⟨c, p⟩ := by rw [← hh.2.1]; exact ψ.left_inv hh.1
  -- the disc lies in the piece
  have h1 : ∀ w ∈ ball (0 : ℂ) 1, ∃ q : (Y c).S, ψ.symm w = ⟨c, q⟩ := fun w hw => by
    let _ : TopologicalSpace I := ⊥
    have : DiscreteTopology I := ⟨rfl⟩
    have h2 : IsLocallyConstant fun x : (NodedSurface.sigma Y).S => x.1 := (IsLocallyConstant.iff_continuous _).2 (continuous_sigma fun _ => continuous_const)
    have h3 : (ψ.symm w).1 = c := (h2.apply_eq_of_isPreconnected ((convex_ball (0 : ℂ) 1).isPreconnected.image _ (ψ.continuousOn_symm.mono ht))
      ⟨w, hw, rfl⟩ ⟨0, mem_ball_self one_pos, h0⟩)
    generalize ψ.symm w = z at h3 ⊢
    obtain ⟨c', q⟩ := z
    obtain rfl : c' = c := h3
    exact ⟨q, rfl⟩
  have hO : IsOpen {q : (Y c).S | (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∈ ψ.source ∧ ‖ψ ⟨c, q⟩‖ < 1} := by
    have h2 := (ψ.isOpen_inter_preimage (isOpen_ball (α := ℂ) (x := 0) (ε := 1))).preimage (isOpenEmbedding_pieceMk (Y := Y) c).continuous
    convert h2 using 1
    ext q
    simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_ball_zero_iff]
    rfl
  have hs : ∀ q, q ∈ ((pieceChart c ψ).restrOpen _ hO).source ↔ (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∈ ψ.source ∧ ‖ψ ⟨c, q⟩‖ < 1 := fun q => by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨fun h => h.2, fun h => ⟨(pieceChart_source c ψ q).2 h.1, h⟩⟩
  have hsym : ∀ w ∈ ball (0 : ℂ) 1, w ∈ ((pieceChart c ψ).restrOpen _ hO).target ∧
      (⟨c, ((pieceChart c ψ).restrOpen _ hO).symm w⟩ : (NodedSurface.sigma Y).S) = ψ.symm w := fun w hw => by
    obtain ⟨q, hq⟩ := h1 w hw
    have h2 : ψ ⟨c, q⟩ = w := by rw [← hq]; exact ψ.right_inv (ht hw)
    have h3 : q ∈ ((pieceChart c ψ).restrOpen _ hO).source := (hs q).2 ⟨hq ▸ ψ.map_target (ht hw), by rw [h2]; simpa using hw⟩
    have h4 : (pieceChart c ψ).restrOpen _ hO q = w := h2
    refine ⟨h4 ▸ OpenPartialHomeomorph.map_source _ h3, ?_⟩
    rw [← h4, OpenPartialHomeomorph.left_inv _ h3, h4, hq]
  refine ⟨(pieceChart c ψ).restrOpen _ hO, SmallDiskStructure.P1soHolChart_restrOpen (pieceChart_isHolChart hh) hO, ?_, fun q => rfl, hs, fun w hw => (hsym w hw).2⟩
  refine Subset.antisymm (fun w hw => ?_) fun w hw => (hsym w hw).1
  have h2 := ((hs _).1 (OpenPartialHomeomorph.map_target _ hw)).2
  have h3 : ψ ⟨c, ((pieceChart c ψ).restrOpen _ hO).symm w⟩ = w := OpenPartialHomeomorph.right_inv ((pieceChart c ψ).restrOpen _ hO) hw
  rw [h3] at h2
  simpa using h2

end Free

/-! ## 2. The floors -/

section Floors

variable {k : ℕ} {r ρ : Fin k → ℝ}

/-- For every floor `e` below the highest one of the glued building there is an interface `m` with `r_m = 0` such that `e` ends at `m`. -/
theorem exists_floor_step {e : ℕ} (he : e < floorIndex r k) : ∃ m : Fin k, r m = 0 ∧ floorIndex r m = e := by
  classical
  have h1 : ∃ i, e + 1 ≤ floorIndex r i := ⟨k, he⟩
  set i := Nat.find h1 with hi
  have h2 : e + 1 ≤ floorIndex r i := Nat.find_spec h1
  have h3 : i ≤ k := Nat.find_min' h1 he
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by rw [h, floorIndex_zero] at h2; omega
  have h4 : floorIndex r j ≤ e := by
    have := Nat.find_min h1 (m := j) (by omega)
    omega
  have hjk : j < k := by omega
  rw [hj] at h2
  by_cases h0 : r ⟨j, hjk⟩ = 0
  · have := floorIndex_succ_of_eq (r := r) (m := ⟨j, hjk⟩) h0
    exact ⟨⟨j, hjk⟩, h0, by simp only at this ⊢; omega⟩
  · have := floorIndex_succ_of_ne (r := r) (m := ⟨j, hjk⟩) h0
    simp only at this; omega

/-- If every zero of `ρ` is a zero of `r`, two floors of one floor for `r` are in one floor for `ρ`. -/
theorem floorIndex_class (h : ∀ m, ρ m = 0 → r m = 0) {i j : ℕ} (hij : floorIndex r i = floorIndex r j) : floorIndex ρ i = floorIndex ρ j := by
  have key : ∀ i j : ℕ, i ≤ j → floorIndex r i = floorIndex r j → floorIndex ρ i = floorIndex ρ j := fun i j hij h1 =>
    (floorIndex_eq_iff hij).2 fun m h2 h3 h4 => (floorIndex_eq_iff hij).1 h1 m h2 h3 (h m h4)
  rcases le_total i j with h1 | h1
  · exact key i j h1 hij
  · exact (key j i h1 hij.symm).symm

/-- A floor of `S` for each floor of the glued building. -/
theorem exists_floorRep (r : Fin k → ℝ) : ∃ i₀ : ℕ → Fin (k + 1), ∀ e ≤ floorIndex r k, floorIndex r (i₀ e) = e := by
  have h : ∀ e, ∃ i : Fin (k + 1), e ≤ floorIndex r k → floorIndex r i = e := fun e => by
    by_cases he : e ≤ floorIndex r k
    · obtain ⟨l, h1, h2⟩ := exists_floorIndex_eq le_rfl he
      exact ⟨⟨l, by omega⟩, fun _ => h2⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose i₀ h using h
  exact ⟨i₀, h⟩

variable {ι : Type} {𝒰 : Ultrafilter ι}

/-- The zeros of `r_n` do not depend on `n`, for almost all `n`; they are zeros of the limit. -/
theorem exists_zeros {r₀ : Fin k → ℝ} {r : ι → Fin k → ℝ} (h : Tendsto r 𝒰 (𝓝 r₀)) : ∃ ρ : Fin k → ℝ, (∀ᶠ n in 𝒰, ∀ m, r n m = 0 ↔ ρ m = 0) ∧ ∀ m, ρ m = 0 → r₀ m = 0 := by
  classical
  refine ⟨fun m => if ∀ᶠ n in 𝒰, r n m = 0 then 0 else 1, eventually_all.2 fun m => ?_, fun m hm => ?_⟩
  · by_cases h0 : ∀ᶠ n in 𝒰, r n m = 0
    · filter_upwards [h0] with n hn
      simp [hn, h0]
    · filter_upwards [Ultrafilter.eventually_not.2 h0] with n hn
      simp [hn, h0]
  · have h0 : ∀ᶠ n in 𝒰, r n m = 0 := by by_contra h0; simp [h0] at hm
    exact tendsto_nhds_unique (((continuous_apply m).tendsto r₀).comp h) (tendsto_const_nhds.congr' (h0.mono fun _ h => h.symm))

end Floors

/-! ## 3. The lifts of the points -/

section Lift

open GWMemoir.General.SmallDiskStructure (unglued unglued_at proj_unglued)

variable {ι : Type} {𝒰 : Ultrafilter ι} {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {a : PlumbingPar X} {aa : ι → PlumbingPar X}
  {k : AlmostComplexStructure E2 X.S} {hk : 𝒟.AgreesOn k} {kk : ι → AlmostComplexStructure E2 X.S} {hkk : ∀ n, 𝒟.AgreesOn (kk n)}

/-- `q_n → p` are lifts of the points `t_n` near `ξ`; if `p` is a nodal point, then the points lie in its neck and also `a_n/z(q_n) → 0`. -/
structure IsLift (𝒰 : Ultrafilter ι) (𝒟 : SmallDiskStructure X) (a : PlumbingPar X) (aa : ι → PlumbingPar X) (t : ∀ n, 𝒟.Glued (aa n)) (ξ : 𝒟.Glued a) (p : X.S)
    (q : ι → X.S) : Prop where
  dom : p ∈ 𝒟.dom a
  proj : 𝒟.proj a p = ξ
  lim : Tendsto q 𝒰 (𝓝 p)
  mem : ∀ᶠ n in 𝒰, q n ∈ 𝒟.dom (aa n)
  eq : ∀ᶠ n in 𝒰, t n = 𝒟.proj (aa n) (q n)
  node : ∀ y : nodalPts X, p = y.1 → a.at' y = 0 ∧ Tendsto (fun n => (aa n).at' y / 𝒟.chart y (q n)) 𝒰 (𝓝 0)

/-- **Lifts exist.** -/
theorem exists_isLift (ha : Tendsto aa 𝒰 (𝓝 a)) (Φ : Degeneration 𝒰 (halfDiscs (c := a) hk) fun n => 𝒟.glueC (aa n) (kk n) (hkk n))
    (h1 : ∀ t ζ, Φ.Lim t ζ ↔ GluedLim 𝒟 𝒰 a aa t ζ) (h2 : ∀ ξ n, Φ.c ξ n = 4 * (aa n).at' (unglued hk ξ)) (h3 : ∀ ξ n, Φ.W ξ n = 𝒟.halfChart (aa n) (unglued hk ξ))
    {t : ∀ n, 𝒟.Glued (aa n)} {ξ : 𝒟.Glued a} (h : Near Φ t ξ) : ∃ p q, IsLift 𝒰 𝒟 a aa t ξ p q := by
  rcases h with h | ⟨hξ, h⟩
  · obtain ⟨p, hp, hn, hpr, q, hq, ht⟩ := (h1 t ξ).1 h
    exact ⟨p, q, hp, hpr, hq, General.mem_dom_of_tendsto ha hq hp hn, ht, fun y hy => absurd (hy ▸ y.2) hn⟩
  · obtain ⟨h4, h5, h6⟩ := h
    simp only [h2, h3] at h4 h5 h6
    set y := unglued hk ⟨ξ, hξ⟩ with hy
    have h7 : ∀ n, ∃ q : X.S, t n ∈ (𝒟.halfChart (aa n) y).source → q ∈ 𝒟.dom (aa n) ∧ q ∈ 𝒟.disk y 1 ∧ 𝒟.proj (aa n) q = t n ∧
        𝒟.halfChart (aa n) y (t n) = 2 * 𝒟.chart y q := fun n => by
      by_cases h : t n ∈ (𝒟.halfChart (aa n) y).source
      · obtain ⟨p, a1, a2, a3, a4⟩ := exists_lift_of_mem (mem_halfChart_source.1 h).1
        exact ⟨p, fun _ => ⟨a1, a2, a3, by rw [halfChart_apply, a4]⟩⟩
      · exact ⟨y.1, fun h' => absurd h' h⟩
    choose q hq using h7
    have hq' := h4.mono fun n h => hq n h
    have h8 : Tendsto (fun n => 𝒟.chart y (q n)) 𝒰 (𝓝 0) := by
      have := h5.const_mul (1 / 2 : ℂ)
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [hq'] with n h
      rw [h.2.2.2]; ring
    have h9 : a.at' y = 0 := unglued_at hk _
    refine ⟨y.1, q, (SmallDiskStructure.nodal_mem_dom_iff y).2 h9, proj_unglued hk ⟨ξ, hξ⟩, ?_, hq'.mono fun n h => h.1, hq'.mono fun n h => h.2.2.1.symm, fun y' hy' => ?_⟩
    · have h10 := General.tendsto_pt (𝒟 := 𝒟) (x := y) h8 (by rw [norm_zero]; exact zero_le_one)
      rw [𝒟.pt_zero] at h10
      refine h10.congr' ?_
      filter_upwards [hq'] with n h
      exact (𝒟.chart y).left_inv h.2.1.1
    · obtain rfl : y = y' := Subtype.ext hy'
      refine ⟨h9, ?_⟩
      have h10 := h6.const_mul (1 / 2 : ℂ)
      rw [mul_zero] at h10
      refine h10.congr' ?_
      filter_upwards [hq'] with n h
      rw [h.2.2.2]
      by_cases h0 : 𝒟.chart y (q n) = 0
      · rw [h0]; simp
      · field_simp; ring

end Lift

/-! ## 4. The data of the glued buildings -/

section Glued

open GWMemoir.General.SmallDiskStructure (pushChart pushChart_hol pushChart_symm pushChart_target pushChart_source pushChart_proj unglued unglued_at proj_unglued)

variable {hB : B.IsBuilding 3 (δ.δ 0).δ} {β : ℝ → ℝ} {𝔅 : BuildingDisks B} {L : BaseLoops B N}

section One

variable {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)} {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB)
  {p : (NodedSurface.sigma Y).S} (hp : p ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x))

include hx hp

theorem glueBuilding_mem_punct : MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p ∈ (glueBuilding β 𝔅 L hk x).punct ↔ p ∈ B.punct :=
  (isShape_withAngles 𝔅 x.2.2).proj_mem_glue_punct hk (admissible_withAngles hx) (𝔅.free_subset_core _) hp

omit hx in
theorem glueBuilding_orbit : (glueBuilding β 𝔅 L hk x).orbit (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p) = B.orbit p :=
  (isShape_withAngles 𝔅 x.2.2).glue_orbit hk (𝔅.free_subset_core _) hp

theorem glueBuilding_isSign {ε : ℝ} : (glueBuilding β 𝔅 L hk x).IsSign (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p) ε ↔ B.IsSign p ε := by
  have h1 := (isShape_withAngles 𝔅 x.2.2).glue_posAll hk (admissible_withAngles hx) (𝔅.free_subset_core _)
    (a' := fun ζ => (glueMap β 𝔅 L hk x ζ).1) (u' := glueQ β 𝔅 L hk x)
  have h2 := (isShape_withAngles 𝔅 x.2.2).glue_negAll hk (admissible_withAngles hx) (𝔅.free_subset_core _)
    (a' := fun ζ => (glueMap β 𝔅 L hk x ζ).1) (u' := glueQ β 𝔅 L hk x)
  have key : ∀ A ⊆ B.punct, MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p ∈ MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' (A ∩ MultiDisks.dom 𝔅.𝒟 (gluePar x)) ↔ p ∈ A := fun A hA => by
    refine ⟨?_, fun h => ⟨p, ⟨h, hp⟩, rfl⟩⟩
    rintro ⟨q, ⟨h3, h4⟩, h5⟩
    exact MultiDisks.eq_of_proj_eq hk (hB.isShape.punct_subset_core (𝔅.free_subset_core _) ⟨hA h3, h4⟩) hp h5 ▸ h3
  have h3 : MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p ∈ (glueBuilding β 𝔅 L hk x).posAll ↔ p ∈ B.posAll :=
    (Set.ext_iff.1 h1 _).trans (key B.posAll fun _ h => Or.inl h)
  have h4 : MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p ∈ (glueBuilding β 𝔅 L hk x).negAll ↔ p ∈ B.negAll :=
    (Set.ext_iff.1 h2 _).trans (key B.negAll fun _ h => Or.inr h)
  rw [BuildingData.IsSign, BuildingData.IsSign, h3, h4]

end One

variable {ι : Type} {𝒰 : Ultrafilter ι} {k₀ : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk₀ : ∀ c, (𝔅.𝒟 c).AgreesOn (k₀ c)}
  {kk : ι → ∀ c, AlmostComplexStructure E2 (Y c).S} {hkk : ∀ n c, (𝔅.𝒟 c).AgreesOn (kk n c)} {x : ι → (GSp δ hB N) 0} {x₀ : (GSp δ hB N) 0}

lemma tendsto_inc {c : I} {q : ι → (Y c).S} {p : (Y c).S} (h : Tendsto q 𝒰 (𝓝 p)) :
    Tendsto (fun n => (⟨c, q n⟩ : (NodedSurface.sigma Y).S)) 𝒰 (𝓝 (⟨c, p⟩ : (NodedSurface.sigma Y).S)) := (continuous_sigmaMk.tendsto _).comp h

/-- The sign of an end is the sign of the puncture. -/
theorem PEnd.isSign (e : PEnd B) : B.IsSign e.pt e.sgn := by
  rcases e with z | z | z
  · exact Or.inl ⟨Or.inr ⟨_, z.2⟩, rfl⟩
  · exact Or.inr ⟨Or.inr ⟨_, z.2⟩, rfl⟩
  · by_cases h : z.1 ∈ B.pos
    · exact Or.inl ⟨Or.inl h, if_pos h⟩
    · exact Or.inr ⟨Or.inl (z.2.resolve_right h), if_neg h⟩

/-- **Points near a puncture** in the polar coordinates of its disc. -/
theorem IsLift.exists_polar {c : I} {t : ∀ n, (𝔅.𝒟 c).Glued (gluePar (x n) c)} {ξ : (𝔅.𝒟 c).Glued (gluePar x₀ c)} {p : (Y c).S} {q : ι → (Y c).S}
    (hl : IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q) (hB : B.IsBuilding 3 (δ.δ 0).δ) (e : PEnd B) (he : e.pt = ⟨c, p⟩)
    (hne : ∀ᶠ n in 𝒰, (⟨c, q n⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) : ∃ P : ι → ℝ × ℝ, Tendsto (fun n => (P n).1) 𝒰 atTop ∧
      (∀ᶠ n in 𝒰, (NodedSurface.sigma Y).polar (𝔅.chart e.pt) (P n) = ⟨c, q n⟩ ∧ 𝔅.chart e.pt ⟨c, q n⟩ = expPolar (P n)) ∧
      ∀ c' (y : nodalPts (Y c')), e.pt = ⟨c', y.1⟩ → Tendsto (fun n => (gluePar (x n) c').at' y / expPolar (P n)) 𝒰 (𝓝 0) := by
  have h1 := 𝔅.isHolChart (Or.inl e.pt_mem)
  have hq : Tendsto (fun n => (⟨c, q n⟩ : (NodedSurface.sigma Y).S)) 𝒰 (𝓝 e.pt) := by rw [he]; exact tendsto_inc hl.lim
  have h2 : Tendsto (fun n => 𝔅.chart e.pt ⟨c, q n⟩) 𝒰 (𝓝 0) := by
    have := ((𝔅.chart e.pt).continuousAt h1.1.1).tendsto.comp hq
    rwa [h1.1.2.1] at this
  have h3 : ∀ᶠ n in 𝒰, (⟨c, q n⟩ : (NodedSurface.sigma Y).S) ∈ (𝔅.chart e.pt).source := hq.eventually ((𝔅.chart e.pt).open_source.mem_nhds h1.1.1)
  have h4 : ∀ᶠ n in 𝒰, 𝔅.chart e.pt ⟨c, q n⟩ ≠ 0 := by
    filter_upwards [h3, hne] with n a b h0
    exact b ((𝔅.chart e.pt).injOn a h1.1.1 (h0.trans h1.1.2.1.symm) ▸ e.pt_mem)
  have h5 : ∀ n, ∃ P : ℝ × ℝ, 𝔅.chart e.pt ⟨c, q n⟩ ≠ 0 → expPolar P = 𝔅.chart e.pt ⟨c, q n⟩ := fun n => by
    by_cases h : 𝔅.chart e.pt ⟨c, q n⟩ = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨P, hP⟩ := exists_expPolar h
      exact ⟨P, fun _ => hP⟩
  choose P hP using h5
  refine ⟨P, ?_, ?_, fun c' y hy => ?_⟩
  · refine (tendsto_radius_atTop h2 h4).congr' ?_
    filter_upwards [h4] with n a
    rw [← hP n a, radius_expPolar]
  · filter_upwards [h3, h4] with n a b
    refine ⟨?_, (hP n b).symm⟩
    rw [NodedSurface.polar, hP n b, (𝔅.chart e.pt).left_inv a]
  · obtain rfl : c = c' := congrArg Sigma.fst (he.symm.trans hy)
    have h6 : p = y.1 := sigma_mk_injective (β := fun c => (Y c).S) (he.symm.trans hy)
    have hf : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h =>
      Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 y.2)
    refine (hl.node y h6).2.congr' ?_
    filter_upwards [h4] with n a
    rw [hP n a, hy, chart_nodal' y hf, sigmaChart_apply]

/-- **The glued maps near a puncture** of the limit. -/
theorem GlueTendsto.near_punct (hβ : IsCutoff β) (h : GlueTendsto 𝒰 x x₀) (hx : ∀ n, x n ∈ glueDom hB) {c : I}
    {t : ∀ n, (𝔅.𝒟 c).Glued (SFT.gluePar (x n) c)} {ξ : (𝔅.𝒟 c).Glued (SFT.gluePar x₀ c)} {p : (Y c).S} {q : ι → (Y c).S}
    (hl : IsLift 𝒰 (𝔅.𝒟 c) (SFT.gluePar x₀ c) (fun n => SFT.gluePar (x n) c) t ξ p q) (e : PEnd B) (he : e.pt = ⟨c, p⟩)
    (hne : ∀ᶠ n in 𝒰, (⟨c, q n⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) : ∃ (P : ι → ℝ × ℝ) (err : ι → Tgt N), Tendsto err 𝒰 (𝓝 0) ∧
      ∀ᶠ n in 𝒰, 𝔅.chart e.pt ⟨c, q n⟩ = expPolar (P n) ∧
        SFT.glueMap β 𝔅 L (hkk n) (x n) ⟨c, t n⟩ = tShift (gluedShift (x n).1 (flo hB e.pt)) (endVal L e (ZSp.par (x n).2.2) (P n) + err n) := by
  obtain ⟨P, h1, h2, h3⟩ := hl.exists_polar hB e he hne
  obtain ⟨err, h4, h5⟩ := h.glueMap_punct (𝔅 := 𝔅) (hkk := hkk) (L := L) hβ hx e h1 h3
  refine ⟨P, err, h4, ?_⟩
  filter_upwards [h2, h5, hl.eq] with n a b d
  refine ⟨a.2, ?_⟩
  rw [← b, a.1, d]
  rfl

variable (𝒰 β L hk₀ hkk x x₀) in
/-- **Data `x_n → x₀` for the gluing of a building**, with almost complex structures `k_n → k₀` on the pieces; the `k_n` are the given one on the discs, and the glued maps
have values in the target `φ(Q)`. -/
structure GlueSeq : Prop where
  tendsto : GlueTendsto 𝒰 x x₀
  mem₀ : x₀ ∈ glueDom hB
  mem : ∀ n, x n ∈ glueDom hB
  charts : ∀ c, ChartsConverge 𝒰 (Y c) (k₀ c) fun n => kk n c
  free : ∀ n z hz, ∀ p ∈ (𝔅.free z hz).symm '' ball 0 1, (kk n p.1).J p.2 = (Y p.1).j.J p.2
  val₀ : ∀ ζ ∉ (glueBuilding β 𝔅 L hk₀ x₀).punct, (glueMap β 𝔅 L hk₀ x₀ ζ).2 ∈ range L.emb
  val : ∀ᶠ n in 𝒰, ∀ ζ ∉ (glueBuilding β 𝔅 L (hkk n) (x n)).punct, (glueMap β 𝔅 L (hkk n) (x n) ζ).2 ∈ range L.emb

namespace GlueSeq

variable (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) {c : I} {t : ∀ n, (𝔅.𝒟 c).Glued (gluePar (x n) c)} {ξ : (𝔅.𝒟 c).Glued (gluePar x₀ c)} {p : (Y c).S} {q : ι → (Y c).S}
  (hl : IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q)

include S hl

theorem lift_map (hβ : IsCutoff β) (hp : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) {e : Fin (B.top + 1)}
    (he : floorIndex x₀.1 e = floorIndex x₀.1 (B.floor ⟨c, p⟩)) :
    Tendsto (fun n => tShift (-gluedShift (x n).1 e) (glueMap β 𝔅 L (hkk n) (x n) ⟨c, t n⟩)) 𝒰 (𝓝 (tShift (-gluedShift x₀.1 e) (glueMap β 𝔅 L hk₀ x₀ ⟨c, ξ⟩))) := by
  have e1 : (⟨c, ξ⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).S) = MultiDisks.proj 𝔅.𝒟 (gluePar x₀) hk₀ ⟨c, p⟩ := congrArg (Sigma.mk c) hl.proj.symm
  have e2 : ∀ᶠ n in 𝒰, (⟨c, t n⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).S) = MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) ⟨c, q n⟩ :=
    hl.eq.mono fun n h => congrArg (Sigma.mk c) h
  rw [e1]
  by_cases hn : p ∈ General.nodalPts (Y c)
  · obtain ⟨h1, h2⟩ := hl.node ⟨p, hn⟩ rfl
    have h3 := S.tendsto.glueMap_node (L := L) (hkk := hkk) hβ S.mem₀ ⟨p, hn⟩ hp hl.lim hl.mem h2 he
    rw [glueMap_core 𝔅 L hk₀ hβ x₀ (MultiDisks.disc_subset_core (x := ⟨p, hn⟩) h1 ⟨p, SmallDiskStructure.self_mem_cdisk ⟨p, hn⟩ zero_le_one, rfl⟩)]
    refine h3.congr' ?_
    filter_upwards [e2] with n a
    rw [a]
  · refine (S.tendsto.glueMap (L := L) (hk₀ := hk₀) (hkk := hkk) hβ S.mem₀ S.mem hl.dom hn hp hl.lim he).congr' ?_
    filter_upwards [e2] with n a
    rw [a]

omit S in
/-- Near a point which is no puncture there are no punctures. -/
theorem lift_notMem (hB : B.IsBuilding 3 (δ.δ 0).δ) (hp : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) : ∀ᶠ n in 𝒰, (⟨c, q n⟩ : (NodedSurface.sigma Y).S) ∉ B.punct :=
  (tendsto_inc hl.lim).eventually (hB.finite_punct.isClosed.isOpen_compl.mem_nhds hp)

theorem mem_punct_iff : (⟨c, ξ⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).S) ∈ (glueBuilding β 𝔅 L hk₀ x₀).punct ↔ (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.punct := by
  rw [← hl.proj]
  exact glueBuilding_mem_punct S.mem₀ (p := ⟨c, p⟩) hl.dom

theorem eventually_punct_iff : ∀ᶠ n in 𝒰, (⟨c, t n⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).S) ∈ (glueBuilding β 𝔅 L (hkk n) (x n)).punct ↔
    (⟨c, q n⟩ : (NodedSurface.sigma Y).S) ∈ B.punct := by
  filter_upwards [hl.eq, hl.mem] with n a b
  rw [a]
  exact glueBuilding_mem_punct (S.mem n) (p := ⟨c, q n⟩) b

omit S in
/-- Punctures near a point `p` are `p`. -/
theorem lift_eq (hB : B.IsBuilding 3 (δ.δ 0).δ) (h : ∀ᶠ n in 𝒰, (⟨c, q n⟩ : (NodedSurface.sigma Y).S) ∈ B.punct) :
    (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.punct ∧ ∀ᶠ n in 𝒰, q n = p := by
  have h1 : Tendsto (fun n => (⟨c, q n⟩ : (NodedSurface.sigma Y).S)) 𝒰 (𝓝 ⟨c, p⟩) := tendsto_inc hl.lim
  refine ⟨hB.finite_punct.isClosed.mem_of_tendsto h1 h, ?_⟩
  filter_upwards [h, h1.eventually ((hB.finite_punct.subset sdiff_subset : (B.punct \ {⟨c, p⟩}).Finite).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with n a b
  by_contra hne
  exact b ⟨a, fun h => hne (sigma_mk_injective (β := fun c => (Y c).S) h)⟩

/-- The floors near a point. -/
theorem lift_floor : (glueBuilding β 𝔅 L hk₀ x₀).floor ⟨c, ξ⟩ = floorIndex x₀.1 (B.floor ⟨c, p⟩) ∧
    ∀ᶠ n in 𝒰, (glueBuilding β 𝔅 L (hkk n) (x n)).floor ⟨c, t n⟩ = floorIndex (x n).1 (B.floor ⟨c, p⟩) := by
  constructor
  · rw [← hl.proj]; exact glueBuilding_floor hk₀ S.mem₀ (p := ⟨c, p⟩) hl.dom
  · have h1 : Tendsto (fun n => (⟨c, q n⟩ : (NodedSurface.sigma Y).S)) 𝒰 (𝓝 ⟨c, p⟩) := tendsto_inc hl.lim
    filter_upwards [hl.eq, hl.mem, h1.eventually ((IsLocallyConstant.iff_eventually_eq _).1 hB.floor_const _)] with n a b d
    rw [a, ← d]
    exact glueBuilding_floor (hkk n) (S.mem n) (p := ⟨c, q n⟩) b

/-- **`u_n → u`** off the punctures. -/
theorem lift_u (hβ : IsCutoff β) (hp : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) :
    Tendsto (fun n => glueQ β 𝔅 L (hkk n) (x n) ⟨c, t n⟩) 𝒰 (𝓝 (glueQ β 𝔅 L hk₀ x₀ ⟨c, ξ⟩)) := by
  rw [L.embedding.tendsto_nhds_iff]
  have h1 := (continuous_snd.tendsto _).comp (S.lift_map (L := L) hl hβ hp (e := flo hB ⟨c, p⟩) rfl)
  have h2 := emb_glueQ hk₀ (S.val₀ ⟨c, ξ⟩ fun h => hp ((S.mem_punct_iff hl).1 h))
  rw [h2]
  refine h1.congr' ?_
  filter_upwards [S.val, S.eventually_punct_iff hl, lift_notMem hl hB hp] with n a b d
  exact (emb_glueQ (hkk n) (a ⟨c, t n⟩ fun h => d (b.1 h))).symm

variable {e : PEnd B} (he : e.pt = ⟨c, p⟩) (hne : ∀ᶠ n in 𝒰, (⟨c, q n⟩ : (NodedSurface.sigma Y).S) ∉ B.punct)

include he hne

/-- **`a_n` near a puncture.** -/
theorem a_end (hβ : IsCutoff β) : Tendsto (fun n => (glueMap β 𝔅 L (hkk n) (x n) ⟨c, t n⟩).1 + e.sgn * (perOf B e.pt / (2 * Real.pi)) * Real.log ‖𝔅.chart e.pt ⟨c, q n⟩‖ -
    gluedShift (x n).1 (flo hB e.pt)) 𝒰 (𝓝 (e.cst (ZSp.par x₀.2.2))) := by
  have := hB.fintypeFree
  obtain ⟨P, err, h1, h2⟩ := S.tendsto.near_punct (𝔅 := 𝔅) (hkk := hkk) (L := L) hβ S.mem hl e he hne
  have h3 := (e.contDiff_cst.continuous.tendsto _).comp S.tendsto.par
  have h4 := h3.add ((continuous_fst.tendsto _).comp h1)
  rw [Prod.fst_zero, add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [h2] with n a
  rw [a.1, a.2, norm_expPolar', Real.log_exp]
  simp only [Function.comp, tShift, endVal, stdVal, Prod.fst_add]
  field_simp
  ring

/-- **`u_n` near a puncture** approaches the periodic orbit. -/
theorem u_end (hβ : IsCutoff β) {P : orbits H} (hP : B.orbit e.pt = some P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) {U : Set Q} (hU : IsOpen U)
    (hγU : range γ.1 ⊆ U) : ∀ᶠ n in 𝒰, glueQ β 𝔅 L (hkk n) (x n) ⟨c, t n⟩ ∈ U := by
  obtain ⟨P', err, h1, h2⟩ := S.tendsto.near_punct (𝔅 := 𝔅) (hkk := hkk) (L := L) hβ S.mem hl e he hne
  obtain ⟨γ', hγ', h3⟩ := L.mem _ _ hP
  obtain ⟨θ, rfl⟩ := exists_loopRot hγ hγ'
  have hc : Continuous (loopRot γ θ).1 := (loopRot γ θ).2.continuous
  set y : ι → S¹ := fun n => ((e.sgn * covOf B e.pt * (P' n).2 + e.phase (ZSp.par (x n).2.2) : ℝ) : S¹) with hy
  obtain ⟨y₀, -, hy₀⟩ := exists_tendsto_of_mem_compact (𝒰 := 𝒰) (t := y) isCompact_univ (Eventually.of_forall fun _ => mem_univ _)
  have h4 : Tendsto (fun n => L.emb ((loopRot γ θ).1 (y n)) + (err n).2) 𝒰 (𝓝 (L.emb ((loopRot γ θ).1 y₀))) := by
    simpa using (((L.smooth.continuous.comp hc).tendsto _).comp hy₀).add ((continuous_snd.tendsto _).comp h1)
  have h5 : Tendsto (fun n => glueQ β 𝔅 L (hkk n) (x n) ⟨c, t n⟩) 𝒰 (𝓝 ((loopRot γ θ).1 y₀)) := by
    rw [L.embedding.tendsto_nhds_iff]
    refine h4.congr' ?_
    filter_upwards [h2, S.val, S.eventually_punct_iff hl, hne] with n a b d f
    refine Eq.trans ?_ (emb_glueQ (hkk n) (b ⟨c, t n⟩ fun h => f (d.1 h))).symm
    rw [a.2, ← h3]; rfl
  exact h5.eventually (hU.mem_nhds (hγU ⟨_, rfl⟩))

omit he hne hl

omit S in
/-- The points of the disc of a free puncture lie in the core, for all parameters. -/
theorem freeChart_core {hz : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos} {y : (Y c).S} (h : (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ (𝔅.free _ hz).source)
    (h' : ‖𝔅.free _ hz ⟨c, y⟩‖ < 1) (a : MultiPar Y) : (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.core 𝔅.𝒟 a :=
  MultiDisks.subset_core_of_disjoint (𝔅.free_nodal _ hz) ⟨_, mem_closedBall_zero_iff.2 h'.le, (𝔅.free _ hz).left_inv h⟩

omit S in
/-- The points of the core are determined by their images. -/
theorem core_inj {a : MultiPar Y} {y y' : (Y c).S} (h : (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.core 𝔅.𝒟 a) (h' : y' ∈ (𝔅.𝒟 c).dom (a c))
    (e : (𝔅.𝒟 c).proj (a c) y = (𝔅.𝒟 c).proj (a c) y') : y = y' :=
  ((SmallDiskStructure.proj_eq_iff (MultiDisks.core_subset_dom h) h').1 e).resolve_right fun ⟨w, hr⟩ =>
    MultiDisks.Rel.not_mem_core (𝒟 := 𝔅.𝒟) (q := ⟨c, y'⟩) ⟨c, w, y, y', rfl, rfl, hr⟩ h

/-- **The coordinates at the punctures of the glued surfaces**: the neck coordinates at the unglued pairs, and the given coordinates at the free punctures. -/
theorem exists_coord (W : ∀ _ : General.nodalPts ((𝔅.𝒟 c).glueC (gluePar x₀ c) (k₀ c) (hk₀ c)), ∀ n, OpenPartialHomeomorph ((𝔅.𝒟 c).Glued (gluePar (x n) c)) ℂ)
    (ξ : (𝔅.𝒟 c).Glued (gluePar x₀ c)) : ∃ V : ∀ n, OpenPartialHomeomorph ((𝔅.𝒟 c).Glued (gluePar (x n) c)) ℂ,
      (∀ h : ξ ∈ General.nodalPts ((𝔅.𝒟 c).glueC (gluePar x₀ c) (k₀ c) (hk₀ c)), V = W ⟨ξ, h⟩) ∧
      ∀ p (hz : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos), (𝔅.𝒟 c).proj (gluePar x₀ c) p = ξ →
        (∀ n, P1soHolChart ((𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c)) (V n) ∧ ball 0 1 ⊆ (V n).target ∧ (V n).symm 0 = (𝔅.𝒟 c).proj (gluePar (x n) c) p) ∧
        (∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 0) → ∃ q : ι → (Y c).S, Tendsto q 𝒰 (𝓝 p) ∧ ∀ᶠ n in 𝒰, (V n).symm (ζ n) = (𝔅.𝒟 c).proj (gluePar (x n) c) (q n)) ∧
        ∀ q : ι → (Y c).S, Tendsto q 𝒰 (𝓝 p) → ∀ᶠ n in 𝒰, (𝔅.𝒟 c).proj (gluePar (x n) c) (q n) ∈ (V n).source ∧
          V n ((𝔅.𝒟 c).proj (gluePar (x n) c) (q n)) = 𝔅.free _ hz ⟨c, q n⟩ := by
  classical
  by_cases h : ξ ∈ General.nodalPts ((𝔅.𝒟 c).glueC (gluePar x₀ c) (k₀ c) (hk₀ c))
  · refine ⟨W ⟨ξ, h⟩, fun _ => rfl, fun p hz hp => ?_⟩
    obtain ⟨y, h0, h1⟩ := (SmallDiskStructure.mem_nodalPts_glueC (hk₀ c)).1 h
    have h2 : p = y.1 := core_inj (𝔅.free_subset_core _ (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr)) ((SmallDiskStructure.nodal_mem_dom_iff y).2 h0) (hp.trans h1.symm)
    exact absurd (mem_nodalPts_sigma.2 (h2 ▸ y.2)) (Set.disjoint_left.1 hB.free_nodal (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr))
  by_cases h' : ∃ p, (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos ∧ (𝔅.𝒟 c).proj (gluePar x₀ c) p = ξ
  swap
  · have h2 : ∀ n, Nonempty (OpenPartialHomeomorph ((𝔅.𝒟 c).Glued (gluePar (x n) c)) ℂ) := fun n =>
      ⟨(p1so_exists_holChart ((𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c)) (Classical.arbitrary _)).choose⟩
    exact ⟨fun n => (h2 n).some, fun h3 => absurd h3 h, fun p hz hp => absurd ⟨p, hz, hp⟩ h'⟩
  obtain ⟨p, hz, hp⟩ := h'
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_freeChart 𝔅 hz
  have hcore : ∀ (a : MultiPar Y), ∀ y ∈ φ.source, (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.core 𝔅.𝒟 a := fun a y hy =>
    freeChart_core ((h4 y).1 hy).1 ((h4 y).1 hy).2 a
  have hd : ∀ n, φ.source ⊆ (𝔅.𝒟 c).dom (gluePar (x n) c) := fun n y hy => MultiDisks.core_subset_dom (hcore (gluePar (x n)) y hy)
  have hi : ∀ n, InjOn ((𝔅.𝒟 c).proj (gluePar (x n) c)) φ.source := fun n y hy y' hy' e => core_inj (hcore _ y hy) (hd n hy') e
  have hfh := 𝔅.free_hol _ hz
  have hps : p ∈ φ.source := (h4 p).2 ⟨hfh.1, by rw [hfh.2.1, norm_zero]; exact one_pos⟩
  have hp0 : φ p = 0 := (h3 p).trans hfh.2.1
  have hp1 : φ.symm 0 = p := by rw [← hp0, φ.left_inv hps]
  refine ⟨fun n => pushChart φ (hd n) (hi n), fun h3 => absurd h3 h, fun p' hz' hp' => ?_⟩
  obtain rfl : p = p' := core_inj (𝔅.free_subset_core _ (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr))
    (MultiDisks.core_subset_dom (𝔅.free_subset_core _ (hz'.elim (fun h => Or.inl (Or.inl h)) Or.inr))) (hp.trans hp'.symm)
  refine ⟨fun n => ⟨pushChart_hol _ _ (hkk n c) (holChart_withJ h1 fun y hy => S.free n _ hz ⟨c, y⟩ ?_), ?_, ?_⟩, fun ζ hζ => ⟨fun n => φ.symm (ζ n), ?_, Eventually.of_forall fun n => rfl⟩,
    fun q hq => ?_⟩
  · exact ⟨_, mem_ball_zero_iff.2 ((h4 y).1 hy).2, (𝔅.free _ hz).left_inv ((h4 y).1 hy).1⟩
  · rw [pushChart_target, h2]
  · rw [pushChart_symm, hp1]
  · have := (φ.continuousAt_symm (h2 ▸ mem_ball_self one_pos)).tendsto.comp hζ
    rwa [hp1] at this
  · filter_upwards [hq.eventually (φ.open_source.mem_nhds hps)] with n a
    exact ⟨by rw [pushChart_source]; exact ⟨_, a, rfl⟩, (pushChart_proj _ _ a).trans (h3 _)⟩

/-- **Glued buildings converge.** For data `x_n → x₀` the glued surfaces form degenerating families `Φ c`, and the glued buildings of the `x_n` converge along `Φ` to the glued
building of `x₀`. The points `t_n` converge to `ζ` if they have lifts to `S` which converge to a lift of `ζ`; the free special points correspond by the projections of `S`;
for every floor `i` of `S` the level `s` of its floor is `s_i(x_n) - s_i(x₀)`, up to a term which converges to `0`; and the coordinates of the necks are twice the ones of `S`. -/
theorem exists_buildingLim (hβ : IsCutoff β) :
    ∃ (Φ : ∀ c, Degeneration 𝒰 (halfDiscs (c := gluePar x₀ c) (hk₀ c)) fun n => (𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c))
      (Λ : BuildingLim Φ (glueBuilding β 𝔅 L hk₀ x₀) fun n => glueBuilding β 𝔅 L (hkk n) (x n)),
      (∀ c t ζ, (Φ c).Lim t ζ ↔ GluedLim (𝔅.𝒟 c) 𝒰 (gluePar x₀ c) (fun n => gluePar (x n) c) t ζ) ∧
      (∀ n c p, (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.free → Λ.tr n c ((𝔅.𝒟 c).proj (gluePar x₀ c) p) = (𝔅.𝒟 c).proj (gluePar (x n) c) p) ∧
      (∀ i : Fin (B.top + 1), Tendsto (fun n => gluedShift (x n).1 i - gluedShift x₀.1 i - Λ.s (floorIndex x₀.1 i) n) 𝒰 (𝓝 0)) ∧
      (∀ c ξ n, (Φ c).c ξ n = 4 * (gluePar (x n) c).at' (unglued (hk₀ c) ξ)) ∧
      ∀ c ξ n, (Φ c).W ξ n = (𝔅.𝒟 c).halfChart (gluePar (x n) c) (unglued (hk₀ c) ξ) := by
  have hlim : ∀ c, Tendsto (fun n => gluePar (x n) c) 𝒰 (𝓝 (gluePar x₀ c)) := S.tendsto.gluePar S.mem₀ S.mem
  choose Φ hΦ1 hΦ2 hΦ3 using fun c => exists_gluedDegeneration (𝒟 := 𝔅.𝒟 c) (hk := hk₀ c) (hkk := fun n => hkk n c) (hlim c) (S.charts c)
  have hlift : ∀ {c t ξ}, Near (Φ c) t ξ → ∃ p q, IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q := fun {c t ξ} h =>
    exists_isLift (hlim c) (Φ c) (hΦ1 c) (hΦ2 c) (hΦ3 c) h
  -- the floors
  obtain ⟨ρ, hρ, hρ0⟩ := exists_zeros S.tendsto.r
  obtain ⟨i₀, hi₀⟩ := exists_floorRep x₀.1
  have hfl : ∀ i : Fin (B.top + 1), floorIndex x₀.1 (i₀ (floorIndex x₀.1 i)) = floorIndex x₀.1 i := fun i => hi₀ _ (floorIndex_mono _ (Nat.lt_succ_iff.1 i.2))
  have hgl : ∀ i : Fin (B.top + 1), floorIndex ρ (i₀ (floorIndex x₀.1 i)) = floorIndex ρ i := fun i => floorIndex_class hρ0 (hfl i)
  have hρn : ∀ᶠ n in 𝒰, ∀ i, floorIndex (x n).1 i = floorIndex ρ i := hρ.mono fun n h i => floorIndex_congr h i
  set s : ℕ → ι → ℝ := fun e n => gluedShift (x n).1 (i₀ e) - gluedShift x₀.1 (i₀ e) with hs
  have hsi : ∀ i : Fin (B.top + 1), Tendsto (fun n => gluedShift (x n).1 i - gluedShift x₀.1 i - s (floorIndex x₀.1 i) n) 𝒰 (𝓝 0) := fun i => by
    have h1 := (tendsto_gluedShift_sub S.tendsto.r S.mem₀.2 (hfl i)).sub_const (gluedShift x₀.1 i - gluedShift x₀.1 (i₀ (floorIndex x₀.1 i)))
    rw [sub_self] at h1
    refine h1.congr fun n => ?_
    simp only [hs]; ring
  -- lifts of the free special points
  choose R hR using fun (c : I) (ξ : (𝔅.𝒟 c).Glued (gluePar x₀ c)) => SmallDiskStructure.lifts_nonempty ξ
  have hfc : ∀ {a : MultiPar Y} {p : (NodedSurface.sigma Y).S}, p ∈ B.free → p ∈ MultiDisks.core 𝔅.𝒟 a := fun h => 𝔅.free_subset_core _ h
  have hRp : ∀ {c p}, (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.free → R c ((𝔅.𝒟 c).proj (gluePar x₀ c) p) = p := fun {c p} h =>
    (core_inj (hfc h) (hR c _).1 (hR c _).2.symm).symm
  have hfn : ∀ {c p}, (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.free → p ∉ General.nodalPts (Y c) := fun h h' =>
    Set.disjoint_left.1 hB.free_nodal h (mem_nodalPts_sigma.2 h')
  -- the special points of the limit
  have himg : ∀ {A : Set (NodedSurface.sigma Y).S} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)} {c : I}
      {ζ : (𝔅.𝒟 c).Glued (a c)}, (⟨c, ζ⟩ : (MultiDisks.glued 𝔅.𝒟 a hk).S) ∈ MultiDisks.proj 𝔅.𝒟 a hk '' A ↔ ∃ p, (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ A ∧
        (𝔅.𝒟 c).proj (a c) p = ζ := fun {A a k hk c ζ} => by
    constructor
    · rintro ⟨⟨c', p⟩, hp, h⟩
      obtain rfl : c' = c := congrArg Sigma.fst h
      exact ⟨p, hp, sigma_mk_injective (β := fun c => (𝔅.𝒟 c).Glued (a c)) h⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨c, p⟩, hp, rfl⟩
  have hfree₀ : ∀ {c ξ}, (⟨c, ξ⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).S) ∈ (glueBuilding β 𝔅 L hk₀ x₀).free →
      ∃ p, (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.free ∧ (𝔅.𝒟 c).proj (gluePar x₀ c) p = ξ := fun {c ξ} h => by
    rcases h with (h | h) | h
    · obtain ⟨p, hp, h1⟩ := himg.1 h; exact ⟨p, Or.inl (Or.inl hp), h1⟩
    · obtain ⟨p, hp, h1⟩ := himg.1 h; exact ⟨p, Or.inl (Or.inr hp), h1⟩
    · obtain ⟨p, hp, h1⟩ := himg.1 h; exact ⟨p, Or.inr hp, h1⟩
  have hiff : ∀ {A : Set (NodedSurface.sigma Y).S}, A ⊆ B.free → ∀ n c (y : (𝔅.𝒟 c).Glued (gluePar (x n) c)),
      (⟨c, y⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).S) ∈ MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) '' A ↔
        ∃ z, (⟨c, z⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).S) ∈ MultiDisks.proj 𝔅.𝒟 (gluePar x₀) hk₀ '' A ∧ (𝔅.𝒟 c).proj (gluePar (x n) c) (R c z) = y := fun {A} hA n c y => by
    rw [himg]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, himg.2 ⟨p, hp, rfl⟩, by rw [hRp (hA hp)]⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨p, hp, rfl⟩ := himg.1 hz
      exact ⟨p, hp, by rw [hRp (hA hp)]⟩
  choose V hV1 hV2 using fun (c : I) (ξ : (𝔅.𝒟 c).Glued (gluePar x₀ c)) => S.exists_coord (c := c) (Φ c).W ξ
  have hnp : ∀ {c} {ξ : (𝔅.𝒟 c).Glued (gluePar x₀ c)}, (⟨c, ξ⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).S) ∈ (glueBuilding β 𝔅 L hk₀ x₀).neg ∪ (glueBuilding β 𝔅 L hk₀ x₀).pos →
      ∃ p, (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos ∧ (𝔅.𝒟 c).proj (gluePar x₀ c) p = ξ := fun {c ξ} h => by
    rcases h with h | h
    · obtain ⟨p, hp, h1⟩ := himg.1 h; exact ⟨p, Or.inl hp, h1⟩
    · obtain ⟨p, hp, h1⟩ := himg.1 h; exact ⟨p, Or.inr hp, h1⟩
  have hnpf : ∀ {p : (NodedSurface.sigma Y).S}, p ∈ B.neg ∪ B.pos → p ∈ B.free := fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr
  -- a point near a puncture of the limit
  have hend : ∀ {c t ξ p q}, IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q →
      (⟨c, ξ⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).S) ∈ (glueBuilding β 𝔅 L hk₀ x₀).punct → ∃ e : PEnd B, e.pt = ⟨c, p⟩ := fun {c t ξ p q} hl h =>
    PEnd.exists_pt ((S.mem_punct_iff hl).1 h)
  have hne : ∀ {c t ξ p q}, IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q →
      (∀ᶠ n in 𝒰, (⟨c, t n⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).S) ∉ (glueBuilding β 𝔅 L (hkk n) (x n)).punct) →
      ∀ᶠ n in 𝒰, (⟨c, q n⟩ : (NodedSurface.sigma Y).S) ∉ B.punct := fun {c t ξ p q} hl h => by
    filter_upwards [h, S.eventually_punct_iff hl] with n a b using fun h' => a (b.2 h')
  have horb : ∀ {c t ξ p q}, IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q → 
      (glueBuilding β 𝔅 L hk₀ x₀).orbit ⟨c, ξ⟩ = B.orbit ⟨c, p⟩ := fun {c t ξ p q} hl => by
    rw [← hl.proj]; exact glueBuilding_orbit (p := ⟨c, p⟩) hl.dom
  have hfd : ∀ {c p}, (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.free → ∀ y, p ∉ (𝔅.𝒟 c).cdisk y 1 := fun {c p} h y hy => by
    have h1 : ∀ hz : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos, False := fun hz =>
      Set.disjoint_left.1 (𝔅.free_nodal _ hz c y) ⟨0, mem_closedBall_self zero_le_one, (𝔅.free_hol _ hz).2.1 ▸ (𝔅.free _ hz).left_inv (𝔅.free_hol _ hz).1⟩ ⟨p, hy, rfl⟩
    rcases h with (h | h) | h
    · exact h1 (Or.inl h)
    · exact Set.disjoint_left.1 (𝔅.node_mark c y) ⟨p, hy, rfl⟩ h
    · exact h1 (Or.inr h)
  have hstep : ∀ j < floorIndex x₀.1 B.top, ∃ m : Fin B.top, x₀.1 m = 0 ∧ floorIndex x₀.1 m = j ∧ floorIndex x₀.1 (m + 1) = j + 1 ∧
      floorIndex ρ (i₀ j) = floorIndex ρ m ∧ floorIndex ρ (i₀ (j + 1)) = floorIndex ρ (m + 1) := fun j hj => by
    obtain ⟨m, h0, h1⟩ := exists_floor_step hj
    have h2 := floorIndex_succ_of_eq h0
    have h3 := hgl m.castSucc
    have h4 := hgl m.succ
    rw [Fin.val_castSucc, h1] at h3
    rw [Fin.val_succ, h2, h1] at h4
    exact ⟨m, h0, h1, by rw [h2, h1], h3, h4⟩
  refine ⟨Φ, {
    tr := fun n c ξ => (𝔅.𝒟 c).proj (gluePar (x n) c) (R c ξ)
    free_disc := ?_
    tr_inj := ?_
    tr_nodal := ?_
    tr_lim := ?_
    neg_iff := hiff fun _ h => Or.inl (Or.inl h)
    mark_iff := hiff fun _ h => Or.inl (Or.inr h)
    pos_iff := hiff fun _ h => Or.inr h
    g := fun e => floorIndex ρ (i₀ e)
    g_zero := ?_
    g_succ := ?_
    g_top := ?_
    s := s
    s_succ := ?_
    floor_near := ?_
    a_near := ?_
    u_near := ?_
    punct_near := ?_
    glue := ?_
    V := V
    V_nodal := fun c ξ => hV1 c ξ.1 ξ.2
    V_hol := ?_
    V_lim := ?_
    lim_V := ?_
    a_punct := ?_
    u_punct := ?_ }, hΦ1, fun n c p hp => congrArg ((𝔅.𝒟 c).proj (gluePar (x n) c)) (hRp hp), hsi, hΦ2, hΦ3⟩
  · intro c y z hz hd
    obtain ⟨p, hp, rfl⟩ := hfree₀ hz
    rw [SmallDiskStructure.cdisk_eq_image le_rfl] at hd
    obtain ⟨w, hw, h1⟩ := hd
    have h2 : (𝔅.𝒟 c).proj (gluePar x₀ c) p = (𝔅.𝒟 c).proj (gluePar x₀ c) ((𝔅.𝒟 c).pt (unglued (hk₀ c) y) (w / 2)) := h1.symm.trans (halfDiscs_pt (hk₀ c) y w)
    have hw' : ‖w / 2‖ ≤ 1 := by
      have := mem_closedBall_zero_iff.1 hw
      rw [norm_div]; norm_num; linarith
    have h3 : (𝔅.𝒟 c).pt (unglued (hk₀ c) y) (w / 2) ∈ (𝔅.𝒟 c).cdisk (unglued (hk₀ c) y) 1 := SmallDiskStructure.pt_mem_cdisk hw' hw'
    have h4 : p = (𝔅.𝒟 c).pt (unglued (hk₀ c) y) (w / 2) := core_inj (hfc hp) (MultiDisks.core_subset_dom (MultiDisks.disc_subset_core (𝒟 := 𝔅.𝒟) (unglued_at (hk₀ c) y) ⟨_, h3, rfl⟩)) h2
    exact hfd hp _ (h4 ▸ h3)
  · intro n c z hz z' hz' h
    obtain ⟨p, hp, rfl⟩ := hfree₀ hz
    obtain ⟨p', hp', rfl⟩ := hfree₀ hz'
    simp only [hRp hp, hRp hp'] at h
    rw [core_inj (hfc hp) (MultiDisks.core_subset_dom (hfc hp')) h]
  · intro n c z hz
    obtain ⟨p, hp, rfl⟩ := hfree₀ hz
    simp only [hRp hp]
    exact General.proj_notMem_nodalPts (hkk n c) (MultiDisks.core_subset_dom (hfc hp)) (hfn hp)
  · intro c z hz
    obtain ⟨p, hp, rfl⟩ := hfree₀ hz
    exact (hΦ1 c _ _).2 ⟨p, MultiDisks.core_subset_dom (hfc hp), hfn hp, rfl, fun _ => p, tendsto_const_nhds, Eventually.of_forall fun n => by simp only [hRp hp]⟩
  · have h1 := hgl 0
    simpa [floorIndex_zero] using h1
  · intro j hj
    obtain ⟨m, -, -, -, h1, h2⟩ := hstep j hj
    simp only [h1, h2]
    by_cases h0 : ρ m = 0
    · exact Or.inr (floorIndex_succ_of_eq h0)
    · exact Or.inl (floorIndex_succ_of_ne h0)
  · filter_upwards [hρn] with n a
    exact (a B.top).trans (hgl (Fin.last _)).symm
  · intro j hj hg
    obtain ⟨m, h0, h3, h4, h1, h2⟩ := hstep j hj
    have hm : ρ m ≠ 0 := fun hm => by
      have := floorIndex_succ_of_eq hm
      simp only [h1, h2] at hg
      omega
    have h5 : ∀ᶠ n in 𝒰, (x n).1 m ≠ 0 := hρ.mono fun n h h' => hm ((h m).1 h')
    have h6 : Tendsto (fun n => (x n).1 m) 𝒰 (𝓝 0) := h0 ▸ ((continuous_apply m).tendsto x₀.1).comp S.tendsto.r
    have h7 := tendsto_expProfile_atTop h6 (h5.mono fun n h => ((S.mem n).2 m).lt_of_ne' h)
    have h8 := hsi m.castSucc
    have h9 := hsi m.succ
    rw [Fin.val_castSucc, h3] at h8
    rw [Fin.val_succ, h4] at h9
    refine (h7.atTop_add ((h8.sub h9).add_const (gluedShift x₀.1 m.castSucc - gluedShift x₀.1 m.succ))).congr' ?_
    filter_upwards [h5] with n a
    rw [(gluedShift_succ m).2 a]; ring
  · intro c t ξ hN
    obtain ⟨p, q, hl⟩ := hlift hN
    obtain ⟨h1, h2⟩ := S.lift_floor hl
    filter_upwards [h2, hρn] with n a b
    refine (a.trans (b _)).trans ?_
    change _ = floorIndex ρ (i₀ ((glueBuilding β 𝔅 L hk₀ x₀).floor ⟨c, ξ⟩))
    rw [h1]
    exact (hgl (flo hB ⟨c, p⟩)).symm
  · intro c t ξ hξ hN
    obtain ⟨p, q, hl⟩ := hlift hN
    have hp : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∉ B.punct := fun h => hξ ((S.mem_punct_iff hl).2 h)
    have h1 := (continuous_fst.tendsto _).comp (S.lift_map (L := L) hl hβ hp (e := i₀ (floorIndex x₀.1 (B.floor ⟨c, p⟩))) (hfl (flo hB ⟨c, p⟩)))
    have h2 := h1.add_const (gluedShift x₀.1 (i₀ (floorIndex x₀.1 (B.floor ⟨c, p⟩))))
    change Tendsto (fun n => (glueMap β 𝔅 L (hkk n) (x n) ⟨c, t n⟩).1 - s ((glueBuilding β 𝔅 L hk₀ x₀).floor ⟨c, ξ⟩) n) 𝒰 (𝓝 (glueMap β 𝔅 L hk₀ x₀ ⟨c, ξ⟩).1)
    rw [(S.lift_floor hl).1]
    refine (h2.congr fun n => ?_).trans (by simp only [tShift]; rw [neg_add_cancel_right])
    simp only [Function.comp, tShift, hs]; ring
  · intro c t ξ hξ hN
    obtain ⟨p, q, hl⟩ := hlift hN
    exact S.lift_u hl hβ fun h => hξ ((S.mem_punct_iff hl).2 h)
  · intro c t ξ hN ht
    obtain ⟨p, q, hl⟩ := hlift hN
    have h1 : ∀ᶠ n in 𝒰, (⟨c, q n⟩ : (NodedSurface.sigma Y).S) ∈ B.punct := by
      filter_upwards [ht, S.eventually_punct_iff hl] with n a b using b.1 a
    obtain ⟨h2, h3⟩ := lift_eq hl hB h1
    refine ⟨(S.mem_punct_iff hl).2 h2, fun ε hε => ?_, ?_⟩
    · have h4 : B.IsSign ⟨c, p⟩ ε := by
        have h5 := glueBuilding_isSign (β := β) (L := L) (hk := hk₀) S.mem₀ (p := ⟨c, p⟩) hl.dom (ε := ε)
        refine h5.1 ?_
        change (glueBuilding β 𝔅 L hk₀ x₀).IsSign ⟨c, (𝔅.𝒟 c).proj (gluePar x₀ c) p⟩ ε
        rw [hl.proj]; exact hε
      filter_upwards [hl.eq, hl.mem, h3] with n a b d
      change (glueBuilding β 𝔅 L (hkk n) (x n)).IsSign ⟨c, t n⟩ ε
      rw [a]
      exact (glueBuilding_isSign (β := β) (L := L) (hk := hkk n) (S.mem n) (p := ⟨c, q n⟩) b).2 (d ▸ h4)
    · filter_upwards [hl.eq, hl.mem, h3] with n a b d
      change (glueBuilding β 𝔅 L (hkk n) (x n)).orbit ⟨c, t n⟩ = (glueBuilding β 𝔅 L hk₀ x₀).orbit ⟨c, ξ⟩
      rw [horb hl, a, ← d]
      exact glueBuilding_orbit (p := ⟨c, q n⟩) b
  · intro c y hy hg
    obtain ⟨z, z', hz, h0, e1, -⟩ := ((isShape_withAngles 𝔅 x₀.2.2).glue_isIface hk₀ (admissible_withAngles S.mem₀)).1 hy
    have hy0 := unglued_at (hk₀ c) y
    have hzc : z ∈ MultiDisks.core 𝔅.𝒟 (gluePar x₀) := (BuildingData.mem_core_of_nodes hz.1 h0).1
    have e2 : z = ⟨c, (unglued (hk₀ c) y).1⟩ := MultiDisks.injOn_core hk₀ hzc
      (MultiDisks.disc_subset_core (𝒟 := 𝔅.𝒟) hy0 ⟨_, SmallDiskStructure.self_mem_cdisk _ zero_le_one, rfl⟩)
      (e1.trans (congrArg (Sigma.mk c) (proj_unglued (hk₀ c) y).symm))
    have hzt : B.floor z < B.top := by
      have h1 := hB.floor_le z'
      have h2 : B.floor z' = B.floor z + 1 := hz.2
      omega
    have hr0 : x₀.1 ⟨B.floor z, hzt⟩ = 0 := ((admissible_gluePar S.mem₀).iface z z' hz ⟨B.floor z, hzt⟩ rfl).1 h0
    have h1 : (glueBuilding β 𝔅 L hk₀ x₀).floor ⟨c, y.1⟩ = floorIndex x₀.1 (B.floor z) := by
      have := glueBuilding_floor (β := β) (L := L) hk₀ S.mem₀ (p := z) (MultiDisks.core_subset_dom hzc)
      rw [← this]; exact congrArg _ e1.symm
    change floorIndex ρ (i₀ ((glueBuilding β 𝔅 L hk₀ x₀).floor ⟨c, y.1⟩ + 1)) = floorIndex ρ (i₀ ((glueBuilding β 𝔅 L hk₀ x₀).floor ⟨c, y.1⟩)) at hg
    have h3 := hgl (Fin.castSucc ⟨B.floor z, hzt⟩)
    have h4 := hgl (Fin.succ ⟨B.floor z, hzt⟩)
    rw [Fin.val_castSucc] at h3
    rw [Fin.val_succ, floorIndex_succ_of_eq hr0] at h4
    simp only at h3 h4
    rw [h1, h3, h4] at hg
    have hm : ρ ⟨B.floor z, hzt⟩ ≠ 0 := fun hm => by
      have := floorIndex_succ_of_eq hm
      simp only at this
      omega
    filter_upwards [hρ] with n a h5
    rw [hΦ2] at h5
    have h6 : (gluePar (x n)).at' z = 0 := by
      rw [e2, MultiPar.at_mk]
      exact (mul_eq_zero.1 h5).resolve_left (by norm_num)
    exact hm ((a _).1 (((admissible_gluePar (S.mem n)).iface z z' hz ⟨B.floor z, hzt⟩ rfl).1 h6))
  · intro c ξ hξ
    obtain ⟨p, hp, h1⟩ := hnp hξ
    refine Eventually.of_forall fun n => ?_
    obtain ⟨h2, h3, h4⟩ := (hV2 c ξ p hp h1).1 n
    exact ⟨h2, h3, by rw [h4, ← h1, hRp (hnpf hp)]⟩
  · intro c ξ hξ ζ hζ
    obtain ⟨p, hp, h1⟩ := hnp hξ
    obtain ⟨q, h2, h3⟩ := (hV2 c ξ p hp h1).2.1 ζ hζ
    exact (hΦ1 c _ _).2 ⟨p, MultiDisks.core_subset_dom (hfc (hnpf hp)), hfn (hnpf hp), h1, q, h2, h3⟩
  · intro c ξ hξ t ht
    obtain ⟨p, hp, h1⟩ := hnp hξ
    obtain ⟨q, h2, h3⟩ := ((h1 ▸ (hΦ1 c _ _).1 ht : GluedLim (𝔅.𝒟 c) 𝒰 (gluePar x₀ c) (fun n => gluePar (x n) c) t ((𝔅.𝒟 c).proj (gluePar x₀ c) p))).exists_lift (hlim c)
      (MultiDisks.core_subset_dom (hfc (hnpf hp)))
    have h4 := (hV2 c ξ p hp h1).2.2 q h2
    have h5 := ((𝔅.free _ hp).continuousAt (𝔅.free_hol _ hp).1).tendsto.comp (tendsto_inc h2)
    rw [(𝔅.free_hol _ hp).2.1] at h5
    constructor
    · filter_upwards [h3, h4] with n a b
      rw [a]; exact b.1
    · refine h5.congr' ?_
      filter_upwards [h3, h4] with n a b
      rw [a]; exact b.2.symm
  · intro c ξ ε hε P hP
    have hξ : (⟨c, ξ⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).S) ∈ (glueBuilding β 𝔅 L hk₀ x₀).punct := hε.mem
    have hξ' := hξ
    rw [glueBuilding_punct hk₀ S.mem₀, himg] at hξ'
    obtain ⟨p, ⟨hp, hpd⟩, hpξ⟩ := hξ'
    have hpc : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.core 𝔅.𝒟 (gluePar x₀) := hB.isShape.punct_subset_core (𝔅.free_subset_core _) ⟨hp, hpd⟩
    obtain ⟨e, he⟩ := PEnd.exists_pt hp
    have hlp : ∀ {t p' q}, IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p' q → p' = p := fun hl =>
      (core_inj hpc hl.dom (hpξ.trans hl.proj.symm)).symm
    -- the coordinate `V` is a multiple of the coordinate of `S`
    obtain ⟨C, hC, hVC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ t q, IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q →
        ∀ᶠ n in 𝒰, ‖V c ξ n (t n)‖ = C * ‖𝔅.chart e.pt ⟨c, q n⟩‖ := by
      by_cases hf : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos
      · refine ⟨1, one_pos, fun t q hl => ?_⟩
        filter_upwards [(hV2 c ξ p hf hpξ).2.2 q hl.lim, hl.eq] with n a b
        rw [b, a.2, he, chart_free hf, one_mul]
      · have hpn : p ∈ General.nodalPts (Y c) := (free_or_nodal (z := ⟨c, p⟩) (Or.inl hp)).resolve_left hf
        have h0 : (gluePar x₀ c).at' ⟨p, hpn⟩ = 0 := (SmallDiskStructure.nodal_mem_dom_iff ⟨p, hpn⟩).1 hpd
        have hξn : ξ ∈ General.nodalPts ((𝔅.𝒟 c).glueC (gluePar x₀ c) (k₀ c) (hk₀ c)) := (SmallDiskStructure.mem_nodalPts_glueC (hk₀ c)).2 ⟨⟨p, hpn⟩, h0, hpξ⟩
        have hu : unglued (hk₀ c) ⟨ξ, hξn⟩ = ⟨p, hpn⟩ := Subtype.ext (core_inj hpc ((SmallDiskStructure.nodal_mem_dom_iff _).2 (unglued_at (hk₀ c) _))
          (hpξ.trans (proj_unglued (hk₀ c) ⟨ξ, hξn⟩).symm)).symm
        refine ⟨2, two_pos, fun t q hl => ?_⟩
        filter_upwards [hl.eq, hl.mem, hl.lim.eventually (((𝔅.𝒟 c).isOpen_disk ⟨p, hpn⟩ 1).mem_nhds ((𝔅.𝒟 c).self_mem_disk ⟨p, hpn⟩ one_pos))] with n a b d
        rw [hV1 c ξ hξn, hΦ3, hu, a, General.halfChart_apply, SmallDiskStructure.annulusChart_proj b d, he, chart_nodal' ⟨p, hpn⟩ hf, sigmaChart_apply, norm_mul]
        norm_num
    refine ⟨gluedShift x₀.1 (flo hB e.pt) + e.cst (ZSp.par x₀.2.2) + e.sgn * (perOf B e.pt / (2 * Real.pi)) * Real.log C, fun t hN ht => ?_⟩
    obtain ⟨p', q, hl⟩ := hlift hN
    obtain rfl := hlp hl
    have hq := hne hl ht
    have h1 := S.a_end hl he hq hβ
    have h2 := hsi (flo hB e.pt)
    have hsg : ε = e.sgn := by
      have h3 := (glueBuilding_isSign (β := β) (L := L) (hk := hk₀) S.mem₀ (p := ⟨c, p'⟩) hl.dom (ε := ε)).1 (by
        change (glueBuilding β 𝔅 L hk₀ x₀).IsSign ⟨c, (𝔅.𝒟 c).proj (gluePar x₀ c) p'⟩ ε
        rw [hl.proj]; exact hε)
      exact h3.unique hB.isShape (he ▸ e.isSign)
    have hT : perOf B e.pt = P.1.T := by
      have h3 : B.orbit e.pt = some P := by rw [he, ← horb hl]; exact hP
      rw [perOf, h3]; rfl
    have hfe : (glueBuilding β 𝔅 L hk₀ x₀).floor ⟨c, ξ⟩ = floorIndex x₀.1 (flo hB e.pt) := by rw [(S.lift_floor hl).1, he]; rfl
    change Tendsto (fun n => (glueMap β 𝔅 L (hkk n) (x n) ⟨c, t n⟩).1 + ε * (P.1.T / (2 * Real.pi)) * Real.log ‖V c ξ n (t n)‖ -
      s ((glueBuilding β 𝔅 L hk₀ x₀).floor ⟨c, ξ⟩) n) 𝒰 _
    rw [hfe, hsg, ← hT]
    have h3 := ((h1.add h2).add_const (gluedShift x₀.1 (flo hB e.pt) + e.sgn * (perOf B e.pt / (2 * Real.pi)) * Real.log C))
    obtain ⟨P', -, h5, -⟩ := hl.exists_polar hB e he hq
    refine (h3.congr' ?_).trans (le_of_eq (by congr 1; ring))
    filter_upwards [hVC t q hl, h5] with n a b
    rw [a, Real.log_mul hC.ne' (by rw [b.2]; exact norm_ne_zero_iff.2 (expPolar_ne_zero' _))]
    ring
  · intro c ξ hξ P hP γ hγ U hU hγU t hN ht
    obtain ⟨p, q, hl⟩ := hlift hN
    obtain ⟨e, he⟩ := hend hl hξ
    exact S.u_end hl he (hne hl ht) hβ (by rw [he, ← horb hl]; exact hP) hγ hU hγU

end GlueSeq

/-! ## 6. Examples -/

/-- The data of a building itself, `r = 0`, `a = 0` and `ũ = (a, φ ∘ u)`, as a constant sequence. -/
theorem glueSeq_center (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝔅 L v₀) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j) :
    GlueSeq β L 𝒰 (k₀ := fun c => (Y c).j) hk (fun _ => hk) (fun _ => (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v₀) : (GSp δ hB N) 0))
      (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v₀) : (GSp δ hB N) 0) := by
  set x₀ : (GSp δ hB N) 0 := ((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v₀) with hx₀
  have h₀ : x₀ ∈ glueDom hB := mem_glueDom_zero (a := 0) (fun e => by rw [Pi.zero_apply, norm_zero]; norm_num) v₀
  have hval : ∀ ζ ∉ (glueBuilding β 𝔅 L hk x₀).punct, (glueMap β 𝔅 L hk x₀ ζ).2 ∈ range L.emb := fun ζ hζ => by
    obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
    have hp' : p ∉ B.punct := fun h => hζ ((glueBuilding_mem_punct h₀ hp).2 h)
    rw [hx₀, glueMap_zero hk hβ v₀ hp', hv.1 p hp']
    exact ⟨_, rfl⟩
  exact ⟨.const x₀, h₀, fun _ => h₀, fun c => chartsConverge_const _, fun _ _ _ _ _ => rfl, hval, Eventually.of_forall fun _ => hval⟩

/-- **For every building over a closed manifold** there are such data. -/
theorem exists_glueSeq [T2Space Q] [CompactSpace Q] (𝒰 : Ultrafilter ι) (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    ∃ (N : ℕ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (x₀ : (GSp δ hB N) 0) (β : ℝ → ℝ) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j),
      IsCutoff β ∧ x₀.1 = 0 ∧ GlueSeq β L 𝒰 (k₀ := fun c => (Y c).j) hk (fun _ => hk) (fun _ => x₀) x₀ := by
  obtain ⟨N, ⟨L⟩⟩ := exists_baseLoops_compact hB
  obtain ⟨𝔅, -⟩ := exists_buildingDisks hB (U := fun _ => univ) fun _ => univ_mem
  obtain ⟨v₀, hv₀⟩ := exists_center 𝔅 L hB
  exact ⟨N, 𝔅, L, _, _, fun _ => SmallDiskStructure.agreesOn_j, Neck.isCutoff_stdCutoff, rfl, glueSeq_center Neck.isCutoff_stdCutoff hv₀ _⟩

open Ellipsoid in
/-- **An example with an interface**: buildings of height two over the ellipsoid which converge in the sense of `BuildingLim`. -/
theorem exists_buildingLim_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) (𝒰 : Ultrafilter ι) :
    ∃ (I : Type) (_ : Finite I) (X : I → NodalSurface 0) (𝒟 : ∀ c, SmallDiskStructure (X c)) (Z : ι → I → NodalSurface 0)
      (Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c) (B : BuildingData (ellSH hb) (NodedSurface.sigma X)) (Bn : ∀ n, BuildingData (ellSH hb) (NodedSurface.sigma (Z n))),
      B.top = 1 ∧ Nonempty (BuildingLim Φ B Bn) := by
  obtain ⟨δ, I, hI, Y, B, hB, -, -, -, -, -, h1, -⟩ := exists_mapSpace_ellipsoid hb hirr
  obtain ⟨N, 𝔅, L, x₀, β, hk, hβ, h2, S⟩ := exists_glueSeq 𝒰 hB
  obtain ⟨Φ, Λ, -⟩ := S.exists_buildingLim hβ
  refine ⟨I, hI, _, _, _, Φ, _, _, ?_, ⟨Λ⟩⟩
  rw [glueBuilding_top, h2, floorIndex_const_zero le_rfl, h1]

end Glued

end SFT
