import SFT.Examples.PantsEnds
import SFT.Examples.LiftPrimitive

/-!
# Maps to the mapping torus near a closed orbit, and their lifts

For the curves with periodic ends of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1, in the mapping torus of a hyperbolic matrix.

* `MappingTorus.exists_section`: smooth local inverses of the projection `ℝ³ → Q_A`.
* **`EigenBasis.exists_tubeCoord`**: smooth functions `f, g` on `Q_A` which are the coordinates `e^{-μt} U`, `e^{μt} S` near a closed line.
* **`EigenBasis.end_coord`**: along the end of a map which is asymptotic to the orbit, `f` and `g` decay with all derivatives.
* **`EigenBasis.lift_eq_nearP`**: a lift over a connected set which stays near the orbit stays near one line over it.
* `MappingTorus.exists_lift_star`: lifts over star-shaped open sets of the plane.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)
local notation "P2" => EuclideanSpace ℝ (Fin 1 × Fin 2)

namespace SFT

open MappingTorus E3 QuotientMfd

variable {A : SL(2, ℤ)}

instance : Countable (DeckGroup A) :=
  Injective.countable (f := fun g : DeckGroup A => (g.k, g.m, g.n)) fun g h e => by
    simp only [Prod.mk.injEq] at e; exact DeckGroup.ext e.1 e.2.1 e.2.2

namespace MappingTorus

/-- **Smooth local inverses of the projection.** -/
theorem exists_section (z₀ : E3) : ∃ F : MappingTorus A → E3, (∀ᶠ z in 𝓝 z₀, F (proj (DeckGroup A) z) = z) ∧ ∀ᶠ q in 𝓝 (proj (DeckGroup A) z₀), ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ F q ∧ proj (DeckGroup A) (F q) = q := by
  obtain ⟨g, hg⟩ := exists_chart_proj (Γ := DeckGroup A) (proj (DeckGroup A) z₀) (mem_chart_source E3 (proj (DeckGroup A) z₀))
  refine ⟨fun q => g⁻¹ • chartAt E3 (proj (DeckGroup A) z₀) q, hg.mono fun z hz => (congrArg (g⁻¹ • ·) hz).trans (inv_smul_smul g z), ?_⟩
  filter_upwards [(chartAt E3 (proj (DeckGroup A) z₀)).open_source.mem_nhds (mem_chart_source E3 _)] with q hq
  refine ⟨((IsSmoothAction.contDiff_smul g⁻¹).contMDiff.contMDiffAt).comp q (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hq), ?_⟩
  rw [proj_smul, proj_chart hq]

theorem isCoveringMap_proj : IsCoveringMap (proj (DeckGroup A) : E3 → MappingTorus A) :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (E := E3) (G := DeckGroup A)).isCoveringMap

/-- **Lifts over star-shaped open sets.** -/
theorem exists_lift_star {S : Set ℂ} {c : ℂ} (hS : IsOpen S) (hc : StarConvex ℝ c S) {u : ℂ → MappingTorus A} (hu : ContinuousOn u S) {z₀ : ℂ} (h0 : z₀ ∈ S) {e₀ : E3} (he : proj (DeckGroup A) e₀ = u z₀) :
    ∃ F : ℂ → E3, ContinuousOn F S ∧ F z₀ = e₀ ∧ ∀ z ∈ S, proj (DeckGroup A) (F z) = u z := by
  classical
  have : ContractibleSpace S := hc.contractibleSpace ⟨z₀, h0⟩
  have : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := (isCoveringMap_proj (A := A)).existsUnique_continuousMap_lifts ⟨S.domRestrict u, continuousOn_iff_continuous_domRestrict.1 hu⟩ ⟨z₀, h0⟩ e₀ he
  refine ⟨fun z => if h : z ∈ S then F ⟨z, h⟩ else 0, ?_, (dif_pos h0).trans h1, fun z hz => (congrArg _ (dif_pos hz)).trans (congrFun h2 ⟨z, hz⟩)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact F.continuous.congr fun z => by simp

/-- Two lifts over a connected set differ by an element of the group. -/
theorem exists_deck {S : Set ℂ} (hS : IsPreconnected S) (hne : S.Nonempty) {F G : ℂ → E3} (hF : ContinuousOn F S) (hG : ContinuousOn G S) (h : ∀ z ∈ S, proj (DeckGroup A) (F z) = proj (DeckGroup A) (G z)) :
    ∃ g : DeckGroup A, ∀ z ∈ S, F z = g • G z := by
  obtain ⟨z₀, h0⟩ := hne
  obtain ⟨g, hg⟩ := proj_eq_iff.1 (h z₀ h0)
  refine ⟨g, (isCoveringMap_proj (A := A)).eqOn_of_comp_eqOn hS hF ((continuous_const_smul g).comp_continuousOn hG) (fun z hz => ?_) h0 hg.symm⟩
  change proj (DeckGroup A) (F z) = proj (DeckGroup A) (g • G z)
  rw [proj_smul, h z hz]

/-- A continuous function on a connected set with values in a countable set is constant. -/
theorem eq_of_countable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] {S : Set X} (hS : IsPreconnected S) {f : X → Y} (hf : ContinuousOn f S) {T : Set Y} (hT : T.Countable) (h : ∀ x ∈ S, f x ∈ T) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : f x = f y :=
  hT.isTotallyDisconnected _ (image_subset_iff.2 h) (hS.image f hf) (mem_image_of_mem f hx) (mem_image_of_mem f hy)

end MappingTorus

namespace EigenBasis

variable (e : EigenBasis A)

/-! ## 1. Points near a line -/

theorem t_nearP {W : E3} (hW : t W = 0) (r p q : ℝ) : t (e.nearP W r p q) = r := by unfold nearP; exact e.t_lineP hW _ _ _

theorem U_nearP (W : E3) (r p q : ℝ) : e.U (e.nearP W r p q) = e.U W + Real.exp (e.μ * r) * p := by
  unfold nearP lineP
  simp only [map_add, map_smul, U_eU, U_eS, smul_eq_mul, e.U_bas]; ring

theorem S_nearP (W : E3) (r p q : ℝ) : e.S (e.nearP W r p q) = e.S W + Real.exp (-e.μ * r) * q := by
  unfold nearP lineP
  simp only [map_add, map_smul, S_eU, S_eS, smul_eq_mul, e.S_bas]; ring

/-- A vector is determined by `t, U, S`. -/
theorem ext_tUS {v w : E3} (h1 : t v = t w) (h2 : e.U v = e.U w) (h3 : e.S v = e.S w) : v = w := by
  have h4 := e.eq_of_t_eq_zero (v := v - w) (by change t v - t w = 0; rw [h1, sub_self])
  rw [map_sub, map_sub, h2, h3, sub_self, sub_self, zero_smul, zero_smul, add_zero] at h4
  exact sub_eq_zero.1 h4

/-- The point `W_g` with `g W = W_g + k ∂_t`. -/
def mv (g : DeckGroup A) (W : E3) : E3 := g • W - (g.k : ℝ) • dt

theorem t_mv {g : DeckGroup A} {W : E3} (hW : t W = 0) : t (mv g W) = 0 := by
  have h1 : t (g • W) = t W + g.k := rfl
  change t (g • W) - (g.k : ℝ) * t dt = 0
  rw [h1, hW, t_dt]; ring

theorem smul_eq_mv (g : DeckGroup A) (W : E3) : g • W = mv g W + (g.k : ℝ) • dt := by rw [mv]; abel

/-- **The action of the group on the points near a line.** -/
theorem smul_nearP (g : DeckGroup A) (W : E3) (r p q : ℝ) : g • e.nearP W r p q = e.nearP (mv g W) (r + g.k) p q := by
  have h2 : ∀ w, g • (W + w) = mv g W + (g.k : ℝ) • dt + mapL (A ^ g.k) w := fun w => by
    rw [← smul_eq_mv, DeckGroup.smul_def, DeckGroup.smul_def, map_add]; abel
  have h3 : e.nearP W r p q = W + (r • dt + (Real.exp (e.μ * r) * p) • e.eU + (Real.exp (-e.μ * r) * q) • e.eS) := by unfold nearP lineP; abel
  have h4 : ∀ m x y : ℝ, Real.exp (m * (x + y)) = Real.exp (y * m) * Real.exp (m * x) := fun m x y => by rw [← Real.exp_add]; congr 1; ring
  rw [h3, h2, map_add, map_add, map_smul, mapL_dt, map_smul, map_smul, e.map_zpow_eU, e.map_zpow_eS, smul_smul, smul_smul]
  unfold nearP lineP
  rw [h4, h4, add_smul, mul_neg]
  rw [show Real.exp (g.k * e.μ) * Real.exp (e.μ * r) * p = Real.exp (e.μ * r) * p * Real.exp (g.k * e.μ) by ring, show Real.exp (-(g.k * e.μ)) * Real.exp (-e.μ * r) * q = Real.exp (-e.μ * r) * q * Real.exp (-(g.k * e.μ)) by ring]
  abel

/-! ## 2. The coordinates near a closed line -/

/-- The coordinates of the frame along the line through `W`. -/
def frC (W : E3) (z : E3) : P2 := WithLp.toLp 2 fun i => if i = i0 then Real.exp (-e.μ * t z) * (e.U z - e.U W) else Real.exp (e.μ * t z) * (e.S z - e.S W)

theorem frC_zero (W z : E3) : e.frC W z i0 = Real.exp (-e.μ * t z) * (e.U z - e.U W) := by
  change (if i0 = i0 then Real.exp (-e.μ * t z) * (e.U z - e.U W) else Real.exp (e.μ * t z) * (e.S z - e.S W)) = _
  exact if_pos rfl
theorem frC_one (W z : E3) : e.frC W z i1 = Real.exp (e.μ * t z) * (e.S z - e.S W) := by
  change (if i1 = i0 then Real.exp (-e.μ * t z) * (e.U z - e.U W) else Real.exp (e.μ * t z) * (e.S z - e.S W)) = _
  exact if_neg (by decide)

theorem contDiff_frC (W : E3) : ContDiff ℝ ∞ (e.frC W) := by
  refine contDiff_euclidean.2 fun i => ?_
  change ContDiff ℝ ∞ fun z => if i = i0 then _ else _
  split_ifs
  · exact (Real.contDiff_exp.comp (contDiff_const.mul (coordL 1 none).contDiff)).mul (e.U.contDiff.sub contDiff_const)
  · exact (Real.contDiff_exp.comp (contDiff_const.mul (coordL 1 none).contDiff)).mul (e.S.contDiff.sub contDiff_const)

theorem exp_mul_neg (m r : ℝ) : Real.exp (m * r) * Real.exp (-m * r) = 1 := by rw [← Real.exp_add]; simp

theorem nearP_frC {W : E3} (hW0 : t W = 0) (z : E3) : e.nearP W (t z) (e.frC W z i0) (e.frC W z i1) = z := by
  refine e.ext_tUS (e.t_nearP hW0 _ _ _) ?_ ?_
  · rw [U_nearP, frC_zero, ← mul_assoc, exp_mul_neg]; ring
  · rw [S_nearP, frC_one, ← mul_assoc, mul_comm (Real.exp _) (Real.exp _), exp_mul_neg]; ring

theorem frC_nearP {W : E3} (hW0 : t W = 0) (r p q : ℝ) : e.frC W (e.nearP W r p q) i0 = p ∧ e.frC W (e.nearP W r p q) i1 = q := by
  constructor
  · rw [frC_zero, t_nearP _ hW0, U_nearP, add_sub_cancel_left, ← mul_assoc, mul_comm (Real.exp _) (Real.exp _), exp_mul_neg, one_mul]
  · rw [frC_one, t_nearP _ hW0, S_nearP, add_sub_cancel_left, ← mul_assoc, exp_mul_neg, one_mul]

/-- **Coordinates near a closed line.** Let `W + ℝ ∂_t` close after the time `N` and not earlier. There are smooth functions `f, g` on `Q_A`, zero on the closed line, such that all points `q` near it are `[W + r ∂_t + e^{μr} f(q) e_U + e^{-μr} g(q) e_S]`. -/
theorem exists_tubeCoord {W : E3} (hW0 : t W = 0) {N : ℝ} (hN : 0 < N) (hW : proj (DeckGroup A) (W + N • dt) = proj _ W) (hinj : ∀ s s' : ℝ, proj (DeckGroup A) (W + (N * s) • dt) = proj _ (W + (N * s') • dt) → (s : S¹) = s') :
    ∃ (f g : MappingTorus A → ℝ) (V : Set (MappingTorus A)), ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ f ∧ ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ g ∧ IsOpen V ∧
      (∀ s : ℝ, proj (DeckGroup A) (W + s • dt) ∈ V ∧ f (proj (DeckGroup A) (W + s • dt)) = 0 ∧ g (proj (DeckGroup A) (W + s • dt)) = 0) ∧
      ∀ q ∈ V, ∃ r : ℝ, q = proj (DeckGroup A) (e.nearP W r (f q) (g q)) := by
  have hcyl : ∀ y : ℝ × P2, e.cyl W N y = e.nearP W (N * y.1) (y.2 i0) (y.2 i1) := fun y => by
    unfold nearP lineP
    rw [cyl, hW0, zero_add, e.fr_apply, neg_mul, add_assoc _ (_ • e.eU)]
  have h0 : ∀ s : ℝ, e.tub W N (s, 0) = proj _ (W + (N * s) • dt) := fun s => by
    change proj _ (W + (N * s) • dt + e.fr _ 0) = _
    rw [map_zero, add_zero]
  have hper : ∀ y, e.tub W N (y + (1, 0)) = e.tub W N y := fun y => by
    rw [tub, tub, hcyl, hcyl]
    obtain ⟨g, hg⟩ := proj_eq_iff.1 hW
    have hk : (g.k : ℝ) = N := by
      have h2 : t W + g.k = t W + N * t dt := congrArg t hg
      rw [t_dt] at h2; linarith
    have h3 := e.proj_nearP_of_smul (W := W) (W' := W) (g := g) (by rw [hg, hk]) (N * y.1) (y.2 i0) (y.2 i1)
    rw [← h3, hk]
    change proj _ (e.nearP W (N * (y.1 + 1)) ((y.2 + 0) i0) ((y.2 + 0) i1)) = _
    rw [add_zero, mul_add, mul_one]
  have hbij : ∀ y, Bijective (mapD E3 (e.tub W N) y) := fun y => by
    have h1 := e.bijective_mapD_tub W hN.ne' y
    have h2 : finrank ℝ (ℝ × P2) = finrank ℝ E3 := by simp
    exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2 (f := (mapD E3 (e.tub W N) y).toLinearMap)).1 h1⟩
  obtain ⟨φ, hφ1, hφ2, -⟩ := exists_tubular hper (fun s => Eventually.of_forall fun y => e.contMDiff_tub W N y) (fun s => hbij (s, 0)) fun s s' h => by
    rw [h0, h0] at h; exact hinj s s' h
  have hsymm : ∀ (r : ℝ) (v : P2), φ.symm (((r / N : ℝ) : S¹), v) = proj _ (e.nearP W r (v i0) (v i1)) := fun r v => by
    refine (hφ2 (r / N, v)).trans ?_
    rw [tub, hcyl, mul_div_cancel₀ _ hN.ne']
  -- the second component is smooth
  have hsm : ∀ q ∈ φ.source, ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, P2) ∞ (fun q => (φ q).2) q := fun q hq => by
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (φ q).1
    have hq1 : φ q = (((N * s / N : ℝ) : S¹), (φ q).2) := by rw [mul_div_cancel_left₀ _ hN.ne']; exact Prod.ext hs.symm rfl
    obtain ⟨v, hv⟩ : ∃ v, v = (φ q).2 := ⟨_, rfl⟩
    rw [← hv] at hq1
    have hq2 : proj _ (e.nearP W (N * s) (v i0) (v i1)) = q := by rw [← hsymm, ← hq1, φ.left_inv hq]
    obtain ⟨F, a1, a2⟩ := MappingTorus.exists_section (A := A) (e.nearP W (N * s) (v i0) (v i1))
    have a0 := a1.self_of_nhds
    rw [hq2] at a0 a2
    have hGq : e.frC W (F q) = v := by
      rw [a0]
      ext i
      have hi : i = i0 ∨ i = i1 := by
        obtain ⟨a, b⟩ := i; fin_cases a; fin_cases b <;> simp [i0, i1]
      rcases hi with rfl | rfl
      · exact (e.frC_nearP hW0 _ _ _).1
      · exact (e.frC_nearP hW0 _ _ _).2
    have hFq : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ F q := a2.self_of_nhds.1
    have hc : ContinuousAt (fun q => (((t (F q) / N : ℝ) : S¹), e.frC W (F q))) q :=
      ((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp (((coordL 1 none).continuous.continuousAt.comp hFq.continuousAt).div_const N)).prodMk ((e.contDiff_frC W).continuous.continuousAt.comp hFq.continuousAt)
    have hq3 : (((t (F q) / N : ℝ) : S¹), e.frC W (F q)) = φ q := by rw [hGq, a0, t_nearP _ hW0]; exact hq1.symm
    refine (((e.contDiff_frC W).contMDiff.contMDiffAt).comp q hFq).congr_of_eventuallyEq ?_
    filter_upwards [a2, hc.preimage_mem_nhds (φ.open_target.mem_nhds (hq3 ▸ φ.map_source hq))] with q' b1 b2
    have h3 : φ.symm (((t (F q') / N : ℝ) : S¹), e.frC W (F q')) = q' := by rw [hsymm, e.nearP_frC hW0, b1.2]
    have h4 := φ.right_inv b2
    rw [h3] at h4
    exact congrArg Prod.snd h4
  -- the cut-off
  let γ : Set (MappingTorus A) := range fun s : S¹ => φ.symm (s, 0)
  have hγs : γ ⊆ φ.source := by rintro _ ⟨s, rfl⟩; exact φ.map_target (hφ1 s)
  have hγc : IsCompact γ := by
    refine isCompact_range (continuous_iff_continuousAt.2 fun s => ?_)
    exact ContinuousAt.comp (g := φ.symm) (φ.continuousAt_symm (hφ1 s)) (by fun_prop)
  obtain ⟨T, t1, t2, t3⟩ := exists_compact_between hγc φ.open_source hγs
  obtain ⟨χ, c1, c2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, E3)) (n := ⊤) hγc.isClosed t2
  obtain ⟨V, v1, v2, v3⟩ := mem_nhdsSet_iff_exists.1 c1
  have hf : ∀ i, ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ fun q => χ q * (φ q).2 i := fun i q => by
    by_cases hq : q ∈ φ.source
    · have h1 : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q).2 i) q := ((EuclideanSpace.proj i : P2 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt).comp q (hsm q hq)
      exact (χ.contMDiff q).mul h1
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [t1.isClosed.isOpen_compl.mem_nhds fun h => hq (t3 h)] with q' hq'
      rw [c2 q' hq', zero_mul]
  have hline : ∀ s : ℝ, proj (DeckGroup A) (W + s • dt) = φ.symm (((s / N : ℝ) : S¹), 0) := fun s => by
    rw [hsymm]; simp [e.nearP_zero]
  refine ⟨_, _, V ∩ φ.source, hf i0, hf i1, v1.inter φ.open_source, fun s => ?_, fun q hq => ?_⟩
  · have h1 : proj (DeckGroup A) (W + s • dt) ∈ γ := ⟨((s / N : ℝ) : S¹), (hline s).symm⟩
    have h2 : (φ (proj (DeckGroup A) (W + s • dt))).2 = 0 := by rw [hline, φ.right_inv (hφ1 _)]
    exact ⟨⟨v2 h1, hγs h1⟩, by simp [h2], by simp [h2]⟩
  · obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (φ q).1
    refine ⟨N * s, ?_⟩
    have h1 : χ q = 1 := v3 hq.1
    simp only [h1, one_mul]
    rw [← hsymm, mul_div_cancel_left₀ _ hN.ne', show ((s : ℝ) : S¹) = (φ q).1 from hs]
    exact (φ.left_inv hq.2).symm

/-! ## 3. Ends -/

/-- A periodic orbit through `W` closes after the minimal period and not earlier. -/
theorem closed_of_orbit {P : PeriodicOrbit E3 (MappingTorus A)} (hP : IsReebOrbit (mappingTorusSH A) P) {W : E3} (hpt : ∃ γ ∈ P.reps, ∃ c, γ.1 c = proj (DeckGroup A) W) :
    proj (DeckGroup A) (W + P.minPeriod • dt) = proj _ W ∧ (∀ s s' : ℝ, proj (DeckGroup A) (W + (P.minPeriod * s) • dt) = proj _ (W + (P.minPeriod * s') • dt) → (s : S¹) = s') ∧
      ∀ γ ∈ P.reps, ∀ c, ∃ r : ℝ, γ.1 c = proj (DeckGroup A) (W + r • dt) := by
  obtain ⟨γ₀, h1, c, h2⟩ := hpt
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hm := P.minPeriod_pos
  have h3 := eq_line hm (hP γ₀ h1)
  have h4 : ∀ s : ℝ, γ₀.1 ((c + s : ℝ) : S¹) = proj (DeckGroup A) (W + (P.minPeriod * s) • dt) := fun s => by
    rw [h3, mul_add, add_smul, ← add_assoc, ← fl_proj, ← h3 c]
    exact (congrArg _ h2).trans (fl_proj _ _)
  refine ⟨?_, fun s s' h => ?_, fun γ hγ c' => ?_⟩
  · have := h4 1
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero, mul_one] at this
    exact this.symm.trans h2
  · rw [← h4, ← h4] at h
    have := γ₀.2.inj h
    rw [AddCircle.coe_add, AddCircle.coe_add] at this
    exact add_left_cancel this
  · obtain ⟨d, hd⟩ := (P.mem_reps_iff h1).1 hγ
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (c' + d)
    refine ⟨P.minPeriod * (b - c), ?_⟩
    rw [← h4, add_sub_cancel, show ((b : ℝ) : S¹) = c' + d from hb]
    exact hd c'

/-- **The coordinates along an end.** If the map `u` is asymptotic at the point `x` to the orbit through `W`, there are smooth functions `f, g` on `Q_A` such that `f(u)`, `g(u)` decay in polar coordinates, and `u = [W + r ∂_t + e^{μr} f(u) e_U + e^{-μr} g(u) e_S]` near `x`. -/
theorem end_coord {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {a : X.S → ℝ} {u : X.S → MappingTorus A} {k : ℕ} {δ ε c : ℝ} (hk : 3 ≤ k) {P : PeriodicOrbit E3 (MappingTorus A)} (hP : IsReebOrbit (mappingTorusSH A) P)
    {γ : EmbeddedLoop E3 (MappingTorus A)} (hγ : γ ∈ P.reps) (h : X.EndRep k δ ε P a u φ c γ) {W : E3} (hW0 : t W = 0) (hpt : ∃ γ ∈ P.reps, ∃ c, γ.1 c = proj (DeckGroup A) W) :
    ∃ f g : MappingTorus A → ℝ, ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ f ∧ ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ g ∧ P1WiEnd k δ (fun p => f (u (X.polar φ p))) ∧ P1WiEnd k δ (fun p => g (u (X.polar φ p))) ∧
      ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ∃ r : ℝ, u (X.polar φ p) = proj (DeckGroup A) (e.nearP W r (f (u (X.polar φ p))) (g (u (X.polar φ p)))) := by
  obtain ⟨h1, h2, h3⟩ := closed_of_orbit hP hpt
  obtain ⟨f, g, V, f1, g1, hV, h4, h5⟩ := e.exists_tubeCoord hW0 P.minPeriod_pos h1 h2
  have hz : ∀ c, γ.1 c ∈ V ∧ f (γ.1 c) = 0 ∧ g (γ.1 c) = 0 := fun c => by
    obtain ⟨r, hr⟩ := h3 γ hγ c
    rw [hr]; exact h4 r
  obtain ⟨s₁, hs⟩ := h.eventually_mem hk (W := fun _ => V) (hV.preimage continuous_snd) (fun _ => rfl) fun t => (hz _).1
  refine ⟨f, g, f1, g1, (h.u_cls f f1).congr (s₁ := 0) fun p _ => ?_, (h.u_cls g g1).congr (s₁ := 0) fun p _ => ?_, s₁, fun p hp => h5 _ (hs p hp)⟩
  · rw [(hz _).2.1, sub_zero]
  · rw [(hz _).2.2, sub_zero]

/-- **Lifts near a closed line.** Over a connected set on which `u = [W + r ∂_t + e^{μr} f(u) e_U + e^{-μr} g(u) e_S]`, a lift of `u` is near one of the lines over the orbit. -/
theorem lift_eq_nearP {S : Set ℂ} (hS : IsPreconnected S) (hne : S.Nonempty) {u : ℂ → MappingTorus A} {F : ℂ → E3} (hF : ContinuousOn F S) (hu : ∀ z ∈ S, proj (DeckGroup A) (F z) = u z) {f g : MappingTorus A → ℝ} (hf : Continuous f) (hg : Continuous g) {W : E3} (hW0 : t W = 0)
    (h : ∀ z ∈ S, ∃ r : ℝ, u z = proj (DeckGroup A) (e.nearP W r (f (u z)) (g (u z)))) : ∃ d : DeckGroup A, ∀ z ∈ S, F z = e.nearP (mv d W) (t (F z)) (f (u z)) (g (u z)) := by
  have key : ∀ z ∈ S, ∃ d : DeckGroup A, F z = e.nearP (mv d W) (t (F z)) (f (u z)) (g (u z)) := fun z hz => by
    obtain ⟨r, hr⟩ := h z hz
    obtain ⟨d, hd⟩ := proj_eq_iff.1 ((hu z hz).trans hr)
    rw [smul_nearP] at hd
    have h1 : t (F z) = r + d.k := by rw [← hd, t_nearP _ (t_mv hW0)]
    exact ⟨d, by rw [h1]; exact hd.symm⟩
  let B : ℂ → E3 := fun z => F z - e.nearP 0 (t (F z)) (f (u z)) (g (u z))
  have hB : ∀ (V : E3) (r p q : ℝ), e.nearP V r p q - e.nearP 0 r p q = V := fun V r p q => by unfold nearP lineP; abel
  have h2 : ∀ z (d : DeckGroup A), F z = e.nearP (mv d W) (t (F z)) (f (u z)) (g (u z)) → B z = mv d W := fun z d h => by
    refine Eq.trans ?_ (hB (mv d W) (t (F z)) (f (u z)) (g (u z)))
    rw [← h]
  have huc : ContinuousOn u S := (continuous_proj.comp_continuousOn hF).congr fun z hz => (hu z hz).symm
  have hc : ContinuousOn B S := hF.sub ((e.contDiff_nearP 0).continuous.comp_continuousOn (((coordL 1 none).continuous.comp_continuousOn hF).prodMk ((hf.comp_continuousOn huc).prodMk (hg.comp_continuousOn huc))))
  obtain ⟨z₀, h0⟩ := hne
  obtain ⟨d, hd⟩ := key z₀ h0
  refine ⟨d, fun z hz => ?_⟩
  have h1 : B z = B z₀ := eq_of_countable hS hc (countable_range fun d : DeckGroup A => mv d W) (fun z hz => by
    obtain ⟨d, hd⟩ := key z hz
    exact ⟨d, (h2 z d hd).symm⟩) hz h0
  obtain ⟨d', hd'⟩ := key z hz
  rw [h2 z d' hd', h2 z₀ d hd] at h1
  rw [← h1]; exact hd'

end EigenBasis

end SFT
