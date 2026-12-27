import SFT.Building.PubLim
import SFT.Building.NeckLimit
import SFT.Building.DegenerationOfMaps
import GWMemoir.General.PatchCover

/-!
# The maps `φ_n` of a convergent sequence of buildings near a point

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.5.

* `PubLim.sides`: in coordinates the maps `φ_n` of a sequence with `PubLim` satisfy the conditions `SidesSeq`, off the exceptional points.
* `exists_nodalDisks`: small discs at the nodal points, with coordinates which are positive multiples of given ones.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure

noncomputable section

namespace SFT

theorem pointJetConv_shift {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {f : ι → ℂ → F} {g : ℂ → F} {y c : ℂ} (h : PointJetConv ⊤ l f g (y - c)) :
    PointJetConv ⊤ l (fun n z => f n (z - c)) (fun z => g (z - c)) y := by
  have h1 : Tendsto (fun z : ℂ => z - c) (𝓝 y) (𝓝 (y - c)) := (continuous_id.sub continuous_const).tendsto y
  have h2 : Tendsto (fun p : ι × ℂ => (p.1, p.2 - c)) (l ×ˢ 𝓝 y) (l ×ˢ 𝓝 (y - c)) := tendsto_fst.prodMk (h1.comp tendsto_snd)
  refine ⟨(h2.eventually h.smooth).mono fun p hp => ?_, (h1.eventually h.smooth_lim).mono fun z hz => ?_, fun i hi => ?_⟩
  · exact ContDiffAt.comp (g := f p.1) p.2 hp (contDiffAt_id.sub contDiffAt_const)
  · exact ContDiffAt.comp (g := g) z hz (contDiffAt_id.sub contDiffAt_const)
  · simp only [iteratedFDeriv_comp_sub]
    exact (h.tendsto i hi).comp h2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {H : StableHamiltonian E Q m}
  {X : NodalSurface 0} {Z : ℕ → NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal X)} {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Z n))}

/-- **The maps `φ_n` in coordinates.** -/
theorem PubLim.sides (P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn) {N : ℕ} (ψ : Fin N → OpenPartialHomeomorph X.S ℂ) (hψ : ∀ e, P1soHolChart X (ψ e)) (ht : ∀ e, ball 0 16 ⊆ (ψ e).target)
    (hn : ∀ e z, 0 < ‖z‖ → ‖z‖ < 16 → (ψ e).symm z ∉ General.nodalPts X ∧ (ψ e).symm z ∉ P.E) (hi : ∀ e e' z z', 0 < ‖z‖ → ‖z‖ < 16 → 0 < ‖z'‖ → ‖z'‖ < 16 → (ψ e).symm z = (ψ e').symm z' → e = e') :
    SidesSeq Z fun e n z => P.φ n ((ψ e).symm z) := by
  have hs : ∀ e z, ‖z‖ < 16 → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (ψ e).symm z := fun e z hz => (hψ e).smooth_symm z (ht e (mem_ball_zero_iff.2 hz))
  let φ : ∀ n, X.S → (Z n).S := P.φ
  have hsm : ∀ᶠ n in atTop, ∀ q ∉ General.nodalPts X, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (φ n) q ∧ Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ n) q) := P.map.mono fun n h q hq => ⟨h.smooth q hq, h.immersive q hq⟩
  refine ⟨?_, ?_, ?_, ?_, Eventually.of_forall fun n e z i => i.elim0, fun e z₀ h0 h1 => ?_⟩
  · filter_upwards [hsm] with n h e z h0 h1
    exact (h _ (hn e z h0 h1).1).1.comp z (hs e z h1)
  · filter_upwards [hsm] with n h e z h0 h1
    have h2 := mfderiv_comp (g := φ n) (f := (ψ e).symm) z ((h _ (hn e z h0 h1).1).1.mdifferentiableAt (by simp)) ((hs e z h1).mdifferentiableAt (by simp))
    refine Eq.subst (motive := fun K : ℂ →L[ℝ] E2 => Injective K) h2.symm ?_
    refine (h _ (hn e z h0 h1).1).2.comp ?_
    have hzt := ht e (mem_ball_zero_iff.2 h1)
    have h3 : HolChart X.j (ψ e) := ⟨(hψ e).smooth, (hψ e).smooth_symm, (hψ e).holo⟩
    have h4 : LeftInverse (dc (ψ e) ((ψ e).symm z)) (dci (ψ e) ((ψ e).symm z)) := fun w => h3.smoothChart.dc_dci ((ψ e).map_target hzt) w
    have h5 := h4.injective
    rw [dci, (ψ e).right_inv hzt] at h5
    exact h5
  · filter_upwards [P.map] with n h e e' z z' h0 h1 h0' h1' he
    have h2 := h.injOn (hn e z h0 h1).1 (hn e' z' h0' h1').1 he
    obtain rfl := hi e e' z z' h0 h1 h0' h1' h2
    exact ⟨rfl, (ψ e).symm.injOn (ht e (mem_ball_zero_iff.2 h1)) (ht e (mem_ball_zero_iff.2 h1')) h2⟩
  · filter_upwards [P.map] with n h e z h0 h1
    exact h.image_notMem _ (hn e z h0 h1).1
  · have hz : z₀ ∈ (ψ e).target := ht e (mem_ball_zero_iff.2 h1)
    have hch : (NodedSurface.ofNodal X).IsHolChart (shiftChart (ψ e) (-z₀)) ((ψ e).symm z₀) :=
      P1soHolChart.isHolChart (isHol_shiftChart (hψ e) (-z₀)) (by rw [shiftChart_source]; exact (ψ e).map_target hz) (by rw [shiftChart_apply, (ψ e).right_inv hz, add_neg_cancel])
    obtain ⟨A, hA, hA'⟩ := P.str _ (hn e z₀ h0 h1).1 (hn e z₀ h0 h1).2 _ hch
    have e1 : ∀ n z, P.φ n ((shiftChart (ψ e) (-z₀)).symm (z - z₀)) = P.φ n ((ψ e).symm z) := fun n z => by rw [shiftChart_symm, show z - z₀ - -z₀ = z by ring]
    refine ⟨fun n z => A n (z - z₀), ?_, pointJetConv_shift (g := fun _ => mulIC) (by rw [sub_self]; exact hA')⟩
    have h2 : Tendsto (fun p : ℕ × ℂ => (p.1, p.2 - z₀)) (atTop ×ˢ 𝓝 z₀) (atTop ×ˢ 𝓝 (0 : ℂ)) := by
      have h3 : Tendsto (fun z : ℂ => z - z₀) (𝓝 z₀) (𝓝 (z₀ - z₀)) := (continuous_id.sub continuous_const).tendsto z₀
      rw [sub_self] at h3
      exact tendsto_fst.prodMk (h3.comp tendsto_snd)
    have hb : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z₀, 0 < ‖p.2‖ ∧ ‖p.2‖ < 16 := tendsto_snd.eventually ((continuous_norm.continuousAt.eventually (lt_mem_nhds h0)).and (continuous_norm.continuousAt.eventually (gt_mem_nhds h1)))
    filter_upwards [h2.eventually hA, hb, tendsto_fst.eventually hsm] with p hp hb hm w
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => P.φ p.1 ((ψ e).symm z)) p.2 := ((hm _ (hn e _ hb.1 hb.2).1).1.comp p.2 (hs e _ hb.2)).mdifferentiableAt (by simp)
    -- the two differentials
    have h3 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => P.φ p.1 ((shiftChart (ψ e) (-z₀)).symm z)) (p.2 - z₀) : ℂ →L[ℝ] E2) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => P.φ p.1 ((ψ e).symm z)) p.2 := by
      have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z + z₀) (p.2 - z₀) (ContinuousLinearMap.id ℝ ℂ) := ((hasFDerivAt_id (p.2 - z₀)).add_const z₀).hasMFDerivAt
      have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => P.φ p.1 ((ψ e).symm z)) ((fun z : ℂ => z + z₀) (p.2 - z₀)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => P.φ p.1 ((ψ e).symm z)) p.2) := by
        have : ∀ q, q = p.2 → HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => P.φ p.1 ((ψ e).symm z)) q (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => P.φ p.1 ((ψ e).symm z)) p.2) := by
          rintro _ rfl; exact hd.hasMFDerivAt
        exact this _ (sub_add_cancel _ _)
      have h6 := (HasMFDerivAt.comp (p.2 - z₀) h5 h4).mfderiv
      have h7 : (fun z => P.φ p.1 ((shiftChart (ψ e) (-z₀)).symm z)) = (fun z => P.φ p.1 ((ψ e).symm z)) ∘ fun z => z + z₀ := funext fun z => by rw [shiftChart_symm, sub_neg_eq_add]; rfl
      rw [h7]; exact h6.trans (ContinuousLinearMap.comp_id _)
    have h8 := hp w
    have h9 : P.φ p.1 ((shiftChart (ψ e) (-z₀)).symm (p.2 - z₀)) = P.φ p.1 ((ψ e).symm p.2) := e1 _ _
    have key : ∀ K : ℂ →L[ℝ] E2, K = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => P.φ p.1 ((ψ e).symm z)) p.2 → ∀ y : (Z p.1).S, y = P.φ p.1 ((ψ e).symm p.2) → K (A p.1 (p.2 - z₀) w) = (Z p.1).j.J y (K w) →
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => P.φ p.1 ((ψ e).symm z)) p.2 : ℂ →L[ℝ] E2) (A p.1 (p.2 - z₀) w) =
          (Z p.1).j.J (P.φ p.1 ((ψ e).symm p.2)) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => P.φ p.1 ((ψ e).symm z)) p.2 : ℂ →L[ℝ] E2) w) := by
      rintro K rfl y rfl h; exact h
    exact key _ h3 _ h9 h8

/-- **Discs of radius 16 at the nodal points**, disjoint and off a finite set, with multiples of given coordinates. -/
theorem exists_nodalDisks (X : NodalSurface 0) {χ : X.S → OpenPartialHomeomorph X.S ℂ} (hχ : ∀ x ∈ General.nodalPts X, (NodedSurface.ofNodal X).IsHolChart (χ x) x) {F : Set X.S} (hF : F.Finite) (hFn : Disjoint F (General.nodalPts X)) :
    ∃ (l : SphereScale) (𝒟 : SmallDiskStructure X), (∀ x, 𝒟.chart x = scl l (χ x.1)) ∧ (∀ x, closedBall 0 16 ⊆ (𝒟.chart x).target) ∧
      (∀ x y z w, ‖z‖ ≤ 16 → ‖w‖ ≤ 16 → 𝒟.pt x z = 𝒟.pt y w → x = y) ∧ ∀ x z, ‖z‖ ≤ 16 → 𝒟.pt x z ∉ F := by
  have hfin : Finite (General.nodalPts X) := (General.finite_nodalPts X).to_subtype
  obtain ⟨𝒟₁, h1⟩ := exists_smallDiskStructure X (N := fun _ => Fᶜ) fun x => hF.isClosed.isOpen_compl.mem_nhds fun h => disjoint_left.1 hFn h x.2
  have hev : ∀ᶠ t : ℝ in atTop, ∀ x : General.nodalPts X, ∀ z : ℂ, ‖z‖ ≤ 16 → z / t ∈ (χ x.1).target ∧ (χ x.1).symm (z / t) ∈ 𝒟₁.disk x 1 := by
    refine eventually_all.2 fun x => ?_
    obtain ⟨hx, hx0, -⟩ := hχ x.1 x.2
    have h0 : (0 : ℂ) ∈ (χ x.1).target := hx0 ▸ (χ x.1).map_source hx
    have hs : (χ x.1).symm 0 = x.1 := by rw [← hx0]; exact (χ x.1).left_inv hx
    have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ (χ x.1).target ∧ (χ x.1).symm w ∈ 𝒟₁.disk x 1 := by
      have h4 : 𝒟₁.disk x 1 ∈ 𝓝 ((χ x.1).symm 0) := by
        rw [hs]; exact (isOpen_disk x 1).mem_nhds ⟨𝒟₁.mem x, by rw [𝒟₁.zero, norm_zero]; exact one_pos⟩
      have h5 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ (χ x.1).target := (χ x.1).open_target.mem_nhds h0
      exact h5.and (((χ x.1).continuousAt_symm h0).eventually h4)
    obtain ⟨ε, hε, h3⟩ := Metric.nhds_basis_ball.mem_iff.1 h2
    filter_upwards [eventually_gt_atTop (16 / ε), eventually_gt_atTop 0] with t ht ht0 z hz
    refine h3 (mem_ball_zero_iff.2 ?_)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_lt_iff₀ ht0]
    rw [div_lt_iff₀ hε] at ht; linarith
  obtain ⟨t, ht, ht2⟩ := (hev.and (eventually_ge_atTop (2 : ℝ))).exists
  let l : SphereScale := ⟨t, ht2⟩
  have hl : ∀ x : General.nodalPts X, ∀ z : ℂ, (scl l (χ x.1)).symm z = (χ x.1).symm (z / t) := fun x z => scl_symm z
  have hdis : ∀ x y : General.nodalPts X, ∀ z w : ℂ, ‖z‖ ≤ 16 → ‖w‖ ≤ 16 → (scl l (χ x.1)).symm z = (scl l (χ y.1)).symm w → x = y := fun x y z w hz hw h => by
    have a1 := (ht x z hz).2
    have a2 := (ht y w hw).2
    rw [hl, hl] at h
    rw [h] at a1
    exact eq_of_mem (disk_subset_cdisk _ _ a1) (disk_subset_cdisk _ _ a2)
  have hh : ∀ x : General.nodalPts X, HolChart X.j (scl l (χ x.1)) := fun x =>
    have : Nonempty (NodedSurface.ofNodal X).S := ⟨x.1⟩
    
    have h := NodedSurface.IsHolChart.holChart (X := NodedSurface.ofNodal X) (hχ x.1 x.2)
    holChart_scl_chart (k := X.j) ⟨h.smooth, h.smooth_symm, h.holo⟩ l
  let 𝒟 : SmallDiskStructure X :=
    { chart := fun x => scl l (χ x.1)
      hol := fun x => ⟨(hh x).smooth, (hh x).smooth_symm, (hh x).holo⟩
      mem := fun x => by rw [scl_source]; exact (hχ x.1 x.2).1
      zero := fun x => (congrArg ((l.1 : ℂ) * ·) (hχ x.1 x.2).2.1).trans (mul_zero _)
      target := fun x z hz => mem_scl_target (ht x z ((mem_closedBall_zero_iff.1 hz).trans (by norm_num))).1
      disjoint := fun x y hxy => disjoint_left.2 fun p ⟨z, hz, h1⟩ ⟨w, hw, h2⟩ => hxy (hdis x y z w ((mem_closedBall_zero_iff.1 hz).trans (by norm_num)) ((mem_closedBall_zero_iff.1 hw).trans (by norm_num)) (h1.trans h2.symm))
      marked := fun x i => i.elim0 }
  refine ⟨l, 𝒟, fun x => rfl, fun x z hz => mem_scl_target (ht x z (mem_closedBall_zero_iff.1 hz)).1, hdis, fun x z hz h => ?_⟩
  have h2 := (ht x z hz).2
  rw [← hl] at h2
  exact h1 x h2.1 h

end SFT
