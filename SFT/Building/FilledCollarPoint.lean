import SFT.Building.FilledCollarMean
import SFT.Building.FilledCollarSubst
import SFT.Building.CoreCorrection
import SFT.Building.BuildingLinearized

/-!
# The estimate near a point, after a shift of the points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

* **`CoreLocalAt.of_shift`**: let the value of `f_b(x)` at `z` be `L G₀((θ, c), ζ', u'(ζ'), Du'(ζ'))` at the shifted point `ζ' = ψ(c, φ(z))`, where `u'(ζ') = A(c, ζ') u(ψ'(c, ζ')) + a(c, ζ')`, `u` is the section `s_b(x).2` in the coordinate `φ`, and `c = s_b(x).1`.
  If `G₀` is smooth and `s` satisfies the contraction estimate, then `f` satisfies the estimate near the point.
* `contMDiffAt_sev_all`: a section in all levels is smooth off the points.
* `contDiffOn_nodField`: the fields of the values at the nodes are smooth in the values and the point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT

open EndSystem EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}

/-- **The estimate near a point after a shift.** -/
theorem CoreLocalAt.of_shift {G C E Λ C' : Type} [TopologicalSpace G] [FirstCountableTopology G] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace (C × E)] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C']
    {b₀ : G} {hB : B.IsMatched} {θ : G → Λ} (hθ : ContinuousAt θ b₀) {f : G → C × E → (B.sp ℓ hℓ) m} {y : X.S} (hyW : y ∉ W.pts) {φ : OpenPartialHomeomorph X.S ℂ} {c : X.S} (hφ : X.IsHolChart φ c) (hys : y ∈ φ.source) (h0 : φ y ≠ 0)
    (S : ShiftData C' F (φ y)) {O : Set (Λ × C')} (hO : IsOpen O) (hO0 : (θ b₀, 0) ∈ O) {r : ℝ} (hr : 0 < r) {V : Set ℂ} (hV : IsOpen V) (hyV : φ y ∈ V) {G₀ : (Λ × C') × ℂ × F × (ℂ →L[ℝ] F) → F} (hG : ContDiffOn ℝ ∞ G₀ (O ×ˢ V ×ˢ ball 0 r ×ˢ univ))
    {s : G → C × E → C' × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {R : C × E →L[ℝ] C' × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (hs : Contracts s (fun _ => R) b₀) (hs0 : Tendsto (fun b => s b 0) (𝓝 b₀) (𝓝 0))
    {U : Set X.S} (hU : IsOpen U) (hy : y ∈ U)
    (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × E, ‖x‖ < ε → ∀ z ∈ U, z ∉ W.pts → z ∈ φ.source → ((s b x).1, φ z) ∈ S.N → ((s b x).1, S.ψ ((s b x).1, φ z)) ∈ S.N → S.ψ ((s b x).1, φ z) ∈ V →
      S.ψ' ((s b x).1, S.ψ ((s b x).1, φ z)) = φ z ∧ ∃ u' : ℂ → F,
        (∀ᶠ ζ' in 𝓝 (S.ψ ((s b x).1, φ z)), u' ζ' = S.A ((s b x).1, ζ') (EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m (φ.symm (S.ψ' ((s b x).1, ζ'))) (s b x).2) + S.a ((s b x).1, ζ')) ∧
        B.ev hℓ m z (f b x) (X.ds φ z) = S.L ((s b x).1, φ z) (G₀ ((θ b, (s b x).1), S.ψ ((s b x).1, φ z), u' (S.ψ ((s b x).1, φ z)), fderiv ℝ u' (S.ψ ((s b x).1, φ z))))) :
    CoreLocalAt B hℓ m b₀ f y := by
  obtain ⟨O', V', r', o1, o2, o3, v1, v2, r1, hin, hG'⟩ := S.exists_contDiffOn hO hO0 hV hyV hr hG
  obtain ⟨ε, hε, e⟩ := e
  -- `(θ(b), s_b(x).1)` is in `O'`
  obtain ⟨O₁, ho₁, O₂, ho₂, ho⟩ := mem_nhds_prod_iff.1 (o1.mem_nhds o2)
  obtain ⟨ε₁, hε₁, he₁⟩ := Metric.mem_nhds_iff.1 ho₂
  obtain ⟨ε₂, hε₂, he₂⟩ := hs.eventually_small (StrongAt.const R) hs0 hε₁
  have hVo : IsOpen (φ.source ∩ φ ⁻¹' V') := φ.isOpen_inter_preimage v1
  refine CoreLocalAt.of_chart_subst hθ hyW hφ hys h0 o1 o2 r1 v1 v2 hG' hs hs0 (hU.inter hVo) ⟨hy, hys, v2⟩ ⟨min ε ε₂, lt_min hε hε₂, ?_⟩
  filter_upwards [e, he₂, hθ.eventually ho₁] with b b1 b2 b3 x hx z hz hzW
  have hp : (θ b, (s b x).1) ∈ O' := ho ⟨b3, he₁ (mem_ball_zero_iff.2 ((norm_fst_le _).trans_lt (b2 x (hx.trans_le (min_le_right _ _)))))⟩
  obtain ⟨n1, n2, n3⟩ := hin _ hp _ hz.2.2
  obtain ⟨hi, u', hu', hv⟩ := b1 x (hx.trans_le (min_le_left _ _)) z hz.1 hzW hz.2.1 n1 n2 n3
  have hd := hφ.d_vec hz.2.1 (mdiff_sev (hB := hB) hℓ (hℓ.trans (Nat.le_succ ℓ)) m (s b x).2 hzW)
  obtain ⟨k1, k2⟩ := S.fderiv_shift n2 hi hd.differentiableAt hu'
  rw [hv, k1, k2, hd.fderiv, φ.left_inv hz.2.1]
  rfl

/-- **A section in all levels is smooth** off the points of the ends. -/
theorem contMDiffAt_sev_all {hB : B.IsMatched} {hℓ' : 2 ≤ ℓ} {x₀ : ∀ m, (EndBundle.sec hB ℓ hℓ') m} (hx : ∀ m, (EndBundle.sec hB ℓ hℓ').toBase m (x₀ m) = x₀ 0) (m : ℕ) {y : X.S} (hy : y ∉ W.pts) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun z => EndBundle.sev hB hℓ' m z (x₀ m)) y := by
  have e : ∀ k, (fun z => EndBundle.sev hB hℓ' k z (x₀ k)) = fun z => EndBundle.sev hB hℓ' 0 z (x₀ 0) := fun k => funext fun z => by rw [← hx k]; exact (EndBundle.sev_base (hB := hB) (hℓ := hℓ') _ z).symm
  have h1 : ∀ᶠ z in 𝓝 y, ContinuousAt (fun z => EndBundle.sev hB hℓ' m z (x₀ m)) z := by
    filter_upwards [W.finite_pts.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact (NodedSurface.mdiff_of_hloc (k := ℓ + 3) (by omega) ((EndSystem.eventually_notMem hz).mono fun _ hz' => by rw [(e m).trans (e 3).symm]; exact EndSystem.hloc_of_mem (EndBundle.sev_mem hB (x₀ 3)).1 hz')).continuousAt
  refine contMDiffAt_of_hloc h1 fun k => ⟨ℓ + k, by omega, (NodedSurface.isHlocNear_iff_model h1).2 ?_⟩
  rw [(e m).trans (e k).symm]
  exact EndSystem.hloc_of_mem (EndBundle.sev_mem hB (x₀ k)).1 hy

/-- **The fields of the values at the nodes** are smooth in the values and in the point. -/
theorem contDiffOn_nodField {φ : OpenPartialHomeomorph X.S ℂ} {c : X.S} (hφ : X.IsHolChart φ c) : ContDiffOn ℝ ∞ (fun q : B.nodVal × ℂ => B.nodField q.1 (φ.symm q.2)) (univ ×ˢ (φ.target ∩ φ.symm ⁻¹' W.ptsᶜ)) := by
  let b := Module.finBasis ℝ B.nodVal
  have e : (fun q : B.nodVal × ℂ => B.nodField q.1 (φ.symm q.2)) = fun q => ∑ i, b.equivFunL q.1 i • B.nodField (b i) (φ.symm q.2) := funext fun q => by
    conv_lhs => rw [← b.sum_equivFun q.1]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  rw [e]
  refine ContDiffOn.sum fun i _ => ContDiffOn.smul ?_ fun q hq => ?_
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ B.nodVal) => ℝ) i).comp b.equivFunL.toContinuousLinearMap).contDiff.contDiffOn.comp contDiffOn_fst fun _ _ => mem_univ _
  · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ (fun ζ => B.nodField (b i) (φ.symm ζ)) q.2 := by
      exact (EndBundle.nodField_smooth (b i) hq.2.2).comp q.2 (hφ.smooth_symm q.2 hq.2.1)
    exact (h1.contDiffAt.comp q contDiffAt_snd).contDiffWithinAt

end SFT
