import SFT.Compactness.AddedPoints
import SFT.Compactness.SmallArea
import SFT.Compactness.PlaneLimit

/-!
# Convergence at a point where no area is lost

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.2 and 10.2.  The statements and the proofs are ours.

* **`GluedSeq.exists_charts`**: near a point of `X` which is not nodal there are holomorphic coordinates of the glued surfaces `Y_n` on one disc, `z ↦ toY_n (f_n (φ⁻¹ z))` with diffeomorphisms `f_n → id` and a holomorphic coordinate `φ` of `X`.
* `CylHol.toY`: a holomorphic map on `Y_n` read on `X` with the structure `k_n`; `cylHol_of_isPlaneCurve`: the equation in a holomorphic coordinate gives the equation on the surface.
* `IsPlaneCurve.gradient_on_disc`: the bound for the gradient on a disc of radius `s` with small area.
* **`exists_limit_across`**: holomorphic maps on a disc with a common bound for the gradient, which converge at the points `z ≠ 0`, converge at all points, and the limit is holomorphic.
* `smoothConv_of_coords`: from the convergence in these coordinates to the convergence on the surface.
* **`pointLimit`**: `PointLimit J` holds for every `J`.
* **`LimitData.exists_forget'`**: the added points can be forgotten.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT.Compactness

variable {M : ℕ} {Y : ℕ → NodalSurface M}

/-! ## 1. Coordinates of the glued surfaces near a point -/

/-- **Holomorphic coordinates of `Y_n` near a point which is not nodal**, on one disc for all large `n`, with values in a given neighbourhood; from `GluedPresentation.exists_charts`. -/
theorem _root_.GWMemoir.General.GluedSeq.exists_charts (D : GluedSeq Y) {p : D.X.S} (hp : p ∉ nodalPts D.X) {W : Set D.X.S} (hW : W ∈ 𝓝 p) :
    ∃ (φ : OpenPartialHomeomorph D.X.S ℂ) (s : ℝ) (f : ℕ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) D.X.S D.X.S ∞), HolChart D.X.j φ ∧ p ∈ φ.source ∧ φ p = 0 ∧ φ.source ⊆ W ∧ 0 < s ∧ closedBall 0 s ⊆ φ.target ∧
      (∀ q, SmoothConvAt E2 E2 atTop (fun n => f n) (fun q => q) q) ∧
      ∀ᶠ n in atTop, ∃ Ψ : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j Ψ ∧ ball 0 s ⊆ Ψ.target ∧ ∀ z ∈ ball (0 : ℂ) s, f n (φ.symm z) ∈ W ∧ Ψ.symm z = D.toY n (f n (φ.symm z)) := by
  obtain ⟨φ, hφ, hps, h0, hφ1, hφW⟩ := exists_unit_chart (k := D.X.j) p hW
  obtain ⟨f, ρ₀, hρ₀, hρ₁, hf, hΨ⟩ := D.presentation.exists_charts hp hφ hps h0 hφ1
  have hsy : Tendsto φ.symm (𝓝 0) (𝓝 p) := by
    have := (φ.continuousAt_symm (h0 ▸ φ.map_source hps : (0 : ℂ) ∈ φ.target)).tendsto
    rwa [← h0, φ.left_inv hps, h0] at this
  have h1 : ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 0, f z.1 (φ.symm z.2) ∈ W := ((hf p).tendsto.comp (tendsto_id.prodMap hsy)).eventually hW
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 h1
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  have hs0 : 0 < min r ρ₀ := lt_min hr hρ₀
  refine ⟨φ, min r ρ₀, f, hφ, hps, h0, hφW, hs0, (closedBall_subset_closedBall ((min_le_right _ _).trans hρ₁)).trans hφ1, hf, ?_⟩
  filter_upwards [hA, hΨ _ hs0 (min_le_right _ _)] with n hn ⟨Ψ, k1, k2, k3⟩
  exact ⟨Ψ, ⟨k1.smooth, k1.smooth_symm, k1.holo⟩, k2.ge, fun z hz => ⟨hAB hn (hrB (ball_subset_ball (min_le_left _ _) hz)), k3 z⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ}

/-! ## 2. The equation on the surfaces -/

/-- **A holomorphic map on `Y_n`, read on `X`.** -/
theorem _root_.SFT.CylHol.toY (D : GluedSeq Y) {n : ℕ} {a : (Y n).S → ℝ} {u : (Y n).S → Q} {q : D.X.S} (hq : q ∈ D.𝒟.dom (D.c n)) (h : CylHol J.Jtilde (Y n).j a u (D.toY n q)) :
    CylHol J.Jtilde (D.k n) (fun q => a (D.toY n q)) (fun q => u (D.toY n q)) q := by
  have h1 : CylHol J.Jtilde (D.𝒟.glueC (D.c n) (D.k n) (D.agrees n)).j (fun w => a ((D.iso n).φ w)) (fun w => u ((D.iso n).φ w)) (D.𝒟.proj (D.c n) q) :=
    CylHol.comp (f := (D.iso n).φ) h (D.iso n).φ.contMDiffAt fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) ((D.iso n).holo _)
  exact CylHol.comp (f := D.𝒟.proj (D.c n)) h1 (GluingRel.contMDiffAt_proj (G := D.𝒟.plumb (D.c n)) hq) fun v => SmallDiskStructure.proj_holo (D.agrees n) hq v

/-- **The equation in a holomorphic coordinate gives the equation on the surface.** -/
theorem cylHol_of_isPlaneCurve {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S] {j : AlmostComplexStructure E2 S} {φ : OpenPartialHomeomorph S ℂ} (hφ : HolChart j φ) {O : Set ℂ} (hO : IsOpen O)
    {a : S → ℝ} {u : S → Q} {α : ℂ → ℝ} {β : ℂ → Q} (h : IsPlaneCurve J O α β) {y : S} (hy : y ∈ φ.source) (hyO : φ y ∈ O) (ha : a =ᶠ[𝓝 y] fun q => α (φ q)) (hu : u =ᶠ[𝓝 y] fun q => β (φ q)) : CylHol J.Jtilde j a u y := by
  refine CylHol.congr ?_ ha hu
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ α (φ y) := contMDiffAt_iff_contDiffAt.2 (h.smooth_a.contDiffAt (hO.mem_nhds hyO))
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ β (φ y) := h.smooth_u.contMDiffAt (hO.mem_nhds hyO)
  have h3 := hφ.smooth y hy
  refine ⟨h1.comp y h3, h2.comp y h3, fun v => ?_⟩
  set L : ℂ →L[ℝ] ℝ × E := (fderiv ℝ α (φ y)).prod (dQ E β (φ y)) with hL
  have key : ∀ v, tmapM (E := E) (fun q => α (φ q)) (fun q => β (φ q)) y v = L (dC φ y v) := fun v => by
    have a1 := mfderiv_comp y (h1.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp))
    have a2 := mfderiv_comp y (h2.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp))
    have a3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) α (φ y) = fderiv ℝ α (φ y) := mfderiv_eq_fderiv
    refine Prod.ext ?_ ?_
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (α ∘ φ) y : E2 →L[ℝ] ℝ) v = _
      rw [a1, a3]; rfl
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (β ∘ φ) y : E2 →L[ℝ] E) v = _
      rw [a2]; rfl
  have hI : ∀ w : ℂ, L (Complex.I * w) = J.Jtilde (β (φ y)) (L w) := fun w => by
    have e1 : L Complex.I = J.Jtilde (β (φ y)) (L 1) := h.holo _ hyO
    have e2 : J.Jtilde (β (φ y)) (L Complex.I) = -L 1 := by rw [e1]; exact J.toCylJ.sq _ _
    have e3 : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
    have e4 : Complex.I * w = w.re • Complex.I + (-w.im) • (1 : ℂ) := by apply Complex.ext <;> simp
    rw [e4, map_add, map_smul, map_smul, e1]
    conv_rhs => rw [e3, map_add, map_smul, map_smul, map_add, map_smul, map_smul, e2]
    rw [neg_smul, smul_neg]
  rw [key, key, ← hI]
  exact congrArg L (hφ.holo y hy v)

/-! ## 3. Maps on a disc -/

theorem _root_.SFT.IsPlaneCurve.congr {O : Set ℂ} (hO : IsOpen O) {a a' : ℂ → ℝ} {u u' : ℂ → Q} (h : IsPlaneCurve J O a u) (ha : EqOn a' a O) (hu : EqOn u' u O) : IsPlaneCurve J O a' u' := by
  refine ⟨h.smooth_a.congr ha, h.smooth_u.congr hu, fun z hz => ?_⟩
  have h1 : fderiv ℝ a' z = fderiv ℝ a z := (ha.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq
  have h2 : dQ E u' z = dQ E u z := (hu.eventuallyEq_of_mem (hO.mem_nhds hz)).mfderiv_eq
  rw [h1, h2, hu hz]; exact h.holo z hz

variable [CompactSpace Q] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Φ : Q → V}

/-- **The bound for the gradient on a disc of radius `s`.** -/
theorem _root_.SFT.IsPlaneCurve.gradient_on_disc (J : H.CompatibleJ) (hΦ : IsProperEmbedding E Φ) (Λ : ℝ) : ∃ ħ : ℝ, 0 < ħ ∧ ∃ C : ℝ, ∀ (s : ℝ) (a : ℂ → ℝ) (u : ℂ → Q), 0 < s → IsPlaneCurve J (ball 0 s) a u →
    (∀ φ, IsEnergyDensity φ → ∫⁻ z in ball (0 : ℂ) s, ENNReal.ofReal (gradDens φ a z) ≤ ENNReal.ofReal Λ) → ∫⁻ z in ball (0 : ℂ) s, ENNReal.ofReal (omDens H u z) < ENNReal.ofReal ħ →
    ∀ z ∈ ball (0 : ℂ) (s / 2), ∀ c : ℝ, ‖fderiv ℝ (ambC Φ (fun z => a z - c) u) z‖ ≤ C / (s / 2) := by
  obtain ⟨ħ, hħ, C, h⟩ := exists_gradient_bound_of_area J hΦ Λ
  refine ⟨ħ, hħ, C, fun s a u hs hu hE hA z hz c => ?_⟩
  rw [mem_ball_zero_iff] at hz
  have hs2 : 0 < s / 2 := by positivity
  have h1 : MapsTo (fun w : ℂ => z + (s / 2) • w) (ball 0 1) (ball 0 s) := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg hs2.le]; nlinarith
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have h3 := h _ _ (hu.affine isOpen_ball h1 c) (fun φ hφ => ?_) ?_
  · have e : (fun z => ambC Φ (fun z => a z - c) u z) = fun z => ambC Φ a u z - (c, 0) := funext fun z => Prod.ext rfl (sub_zero _).symm
    have e' : fderiv ℝ (ambC Φ (fun z => a z - c) u) z = fderiv ℝ (ambC Φ a u) z := by
      change fderiv ℝ (fun z => ambC Φ (fun z => a z - c) u z) z = _
      rw [e, fderiv_sub_const]
    rw [hu.fderiv_ambC_affine hΦ isOpen_ball (h1 (mem_ball_self one_pos)), norm_smul, Real.norm_of_nonneg hs2.le, smul_zero, add_zero] at h3
    rw [e', le_div_iff₀ hs2, mul_comm]; exact h3
  · refine le_trans (le_of_eq ?_) ((lintegral_rescale_le (S := ball 0 1) measurableSet_ball hs2.ne' h1 fun z => ENNReal.ofReal (gradDens (fun s => φ (s - c)) a z)).trans (hE _ (hφ.shift c)))
    refine setLIntegral_congr_fun measurableSet_ball fun w hw => ?_
    beta_reduce
    rw [gradDens_affine φ ((hu.smooth_a.contDiffAt (isOpen_ball.mem_nhds (h1 hw))).differentiableAt (by simp)), ENNReal.ofReal_mul (sq_nonneg _)]
  · refine lt_of_le_of_lt (le_trans (le_of_eq ?_) (lintegral_rescale_le (S := ball 0 (1 / 2)) measurableSet_ball hs2.ne' (h1.mono_left hsub) fun z => ENNReal.ofReal (omDens H u z))) hA
    refine setLIntegral_congr_fun measurableSet_ball fun w hw => ?_
    beta_reduce
    rw [omDens_affine ((hu.smooth_u.contMDiffAt (isOpen_ball.mem_nhds (h1 (hsub hw)))).mdifferentiableAt (by simp)), ENNReal.ofReal_mul (sq_nonneg _)]

/-- **Limits across a point.**  Holomorphic maps on a disc whose gradients have a common bound, and which converge at the points `z ≠ 0`, converge at every point, jointly in the index and the point; the limit is holomorphic on the disc. -/
theorem exists_limit_across (J : H.CompatibleJ) {r C : ℝ} (hr : 0 < r) (hΦ : IsProperEmbedding E Φ) {a : ℕ → ℂ → ℝ} {u : ℕ → ℂ → Q}
    (h : ∀ᶠ n in atTop, IsPlaneCurve J (ball 0 r) (a n) (u n) ∧ ∀ w ∈ ball (0 : ℂ) r, ‖fderiv ℝ (ambC Φ (a n) (u n)) w‖ ≤ C) {a₀ : ℂ → ℝ} {u₀ : ℂ → Q}
    (hl : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → Tendsto (fun n => a n z) atTop (𝓝 (a₀ z)) ∧ Tendsto (fun n => u n z) atTop (𝓝 (u₀ z))) :
    ∃ (a₁ : ℂ → ℝ) (u₁ : ℂ → Q), IsPlaneCurve J (ball 0 r) a₁ u₁ ∧ (∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → a₁ z = a₀ z ∧ u₁ z = u₀ z) ∧
      ∀ z ∈ ball (0 : ℂ) r, Tendsto (fun p : ℕ × ℂ => a p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (a₁ z)) ∧ Tendsto (fun p : ℕ × ℂ => u p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (u₁ z)) := by
  have hemb := hΦ.isClosedEmbedding.isEmbedding
  -- a point different from `0`
  obtain ⟨z₀, hz₀, hz₀'⟩ : ∃ z₀ ∈ ball (0 : ℂ) r, z₀ ≠ 0 := ⟨((r / 2 : ℝ) : ℂ), by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith, by exact_mod_cast (by positivity : r / 2 ≠ 0)⟩
  have hb : ∀ z ∈ ball (0 : ℂ) r, ball z (r - ‖z‖) ⊆ ball 0 r := fun z hz => ball_subset_ball' (by rw [dist_zero_right]; linarith)
  obtain ⟨φ, hφ, a', u', h', -, hK⟩ := exists_planeCurve_limit J hΦ isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected hz₀ (a := a) (u := u) fun z hz =>
    ⟨r - ‖z‖, C, sub_pos.2 (mem_ball_zero_iff.1 hz), hb z hz, h.mono fun n hn => ⟨hn.1.mono (hb z hz), fun w hw => hn.2 w (hb z hz hw)⟩⟩
  have hpt : ∀ z ∈ ball (0 : ℂ) r, Tendsto (fun n => ambC Φ (fun z => a (φ n) z - a (φ n) z₀) (u (φ n)) z) atTop (𝓝 (ambC Φ a' u' z)) := fun z hz => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) (ℝ × V) (fun _ => 0)).continuous.tendsto _).comp ((hK {z} (singleton_subset_iff.2 hz) isCompact_singleton 0).tendsto_at (mem_singleton z))
    simpa [Function.comp_def, iteratedFDeriv_zero_apply] using this
  have hoff : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → a' z + a₀ z₀ = a₀ z ∧ u' z = u₀ z := fun z hz hz0 => by
    have h1 := hpt z hz
    have h2 := (continuous_fst.tendsto _).comp h1
    have h3 := (continuous_snd.tendsto _).comp h1
    have h4 : a' z = a₀ z - a₀ z₀ := tendsto_nhds_unique h2 (((hl z hz hz0).1.comp hφ.tendsto_atTop).sub ((hl z₀ hz₀ hz₀').1.comp hφ.tendsto_atTop))
    have h5 : Φ (u' z) = Φ (u₀ z) := tendsto_nhds_unique h3 (((hΦ.contMDiff.continuous.tendsto _).comp (hl z hz hz0).2).comp hφ.tendsto_atTop)
    exact ⟨by rw [h4]; ring, hΦ.injective h5⟩
  have hcur : IsPlaneCurve J (ball 0 r) (fun z => a' z + a₀ z₀) u' := by
    have h1 := h'.affine isOpen_ball (O' := ball 0 r) (x := 0) (t := 1) (fun w hw => by simpa using hw) (-a₀ z₀)
    exact h1.congr isOpen_ball (fun z _ => by simp) fun z _ => by simp
  refine ⟨fun z => a' z + a₀ z₀, u', hcur, hoff, fun z hz => ?_⟩
  -- the joint convergence
  set G : ℂ → ℝ × V := ambC Φ (fun z => a' z + a₀ z₀) u' with hG
  have hGc : ContinuousAt G z := (hcur.differentiableAt_ambC hΦ isOpen_ball hz).continuousAt
  have hjoint : Tendsto (fun p : ℕ × ℂ => ambC Φ (a p.1) (u p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (G z)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set C' : ℝ := max C 1 with hC'
    have hC1 : 0 < C' := lt_max_of_lt_right one_pos
    have hN : ∀ᶠ w in 𝓝 z, w ∈ ball (0 : ℂ) r ∧ dist (G w) (G z) < ε / 4 ∧ dist w z < ε / (8 * C') := by
      filter_upwards [isOpen_ball.mem_nhds hz, Metric.tendsto_nhds.1 hGc _ (by positivity : 0 < ε / 4), ball_mem_nhds z (by positivity : 0 < ε / (8 * C'))] with w b1 b2 b3 using ⟨b1, b2, b3⟩
    obtain ⟨w, hw0, hw1, hw2, hw3⟩ := (dense_compl_singleton (0 : ℂ)).inter_nhds_nonempty hN
    have h1 : Tendsto (fun n => ambC Φ (a n) (u n) w) atTop (𝓝 (G w)) := by
      obtain ⟨e1, e2⟩ := hoff w hw1 hw0
      have e3 : G w = (a₀ w, Φ (u₀ w)) := Prod.ext e1 (congrArg Φ e2)
      rw [e3]
      exact (hl w hw1 hw0).1.prodMk_nhds ((hΦ.contMDiff.continuous.tendsto _).comp (hl w hw1 hw0).2)
    filter_upwards [((Metric.tendsto_nhds.1 h1 _ (by positivity : 0 < ε / 4)).and h).prod_mk hN] with ⟨n, x⟩ ⟨⟨e1, e2, e3⟩, e4, _, e5⟩
    dsimp only at e1 e2 e3 e4 e5 ⊢
    have h2 : ‖ambC Φ (a n) (u n) x - ambC Φ (a n) (u n) w‖ ≤ C' * ‖x - w‖ :=
      (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_fderiv_le (fun y hy => e2.differentiableAt_ambC hΦ isOpen_ball hy) (fun y hy => (e3 y hy).trans (le_max_left _ _)) hw1 e4
    have h3 : ‖x - w‖ < ε / (4 * C') := by
      rw [← dist_eq_norm]
      calc dist x w ≤ dist x z + dist w z := dist_triangle_right _ _ _
        _ < ε / (8 * C') + ε / (8 * C') := add_lt_add e5 hw3
        _ = ε / (4 * C') := by field_simp; norm_num
    have h4 : C' * ‖x - w‖ < ε / 4 := by
      calc C' * ‖x - w‖ < C' * (ε / (4 * C')) := mul_lt_mul_of_pos_left h3 hC1
        _ = ε / 4 := by field_simp
    calc dist (ambC Φ (a n) (u n) x) (G z) ≤ dist (ambC Φ (a n) (u n) x) (ambC Φ (a n) (u n) w) + dist (ambC Φ (a n) (u n) w) (G w) + dist (G w) (G z) := dist_triangle4 _ _ _ _
      _ < ε / 4 + ε / 4 + ε / 4 := by rw [dist_eq_norm (ambC Φ (a n) (u n) x)]; exact add_lt_add (add_lt_add (h2.trans_lt h4) e1) hw2
      _ < ε := by linarith
  exact ⟨(continuous_fst.tendsto _).comp hjoint, hemb.tendsto_nhds_iff.2 ((continuous_snd.tendsto _).comp hjoint)⟩

/-- **From coordinates to the surface.**  If maps which are holomorphic for structures `k_n → j` converge uniformly near the points `φ⁻¹(z)` in the coordinates `z ↦ f_n(φ⁻¹(z))`, `f_n → id`, to a holomorphic map, then they converge with all derivatives. -/
theorem smoothConv_of_coords (J : H.CompatibleJ) {X : NodalSurface M} {kk : ℕ → AlmostComplexStructure E2 X.S} (hk : Tendsto kk atTop (𝓝 X.j)) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ)
    {f : ℕ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} (hf : ∀ q, SmoothConvAt E2 E2 atTop (fun n => f n) (fun q => q) q) {r : ℝ} {g : ℕ → X.S → ℝ} {w : ℕ → X.S → Q} {a' : ℂ → ℝ} {u' : ℂ → Q} (hcur : IsPlaneCurve J (ball 0 r) a' u')
    (hj : ∀ z ∈ ball (0 : ℂ) r, Tendsto (fun p : ℕ × ℂ => g p.1 (f p.1 (φ.symm p.2))) (atTop ×ˢ 𝓝 z) (𝓝 (a' z)) ∧ Tendsto (fun p : ℕ × ℂ => w p.1 (f p.1 (φ.symm p.2))) (atTop ×ˢ 𝓝 z) (𝓝 (u' z)))
    {p : X.S} (hp : p ∈ φ.source) (hpr : φ p ∈ ball (0 : ℂ) r) (hh : ∀ᶠ z : ℕ × X.S in atTop ×ˢ 𝓝 p, CylHol J.Jtilde (kk z.1) (g z.1) (w z.1) z.2) :
    SmoothConvAt E2 ℝ atTop g (fun q => a' (φ q)) p ∧ SmoothConvAt E2 E atTop w (fun q => u' (φ q)) p ∧ CylHol J.Jtilde X.j (fun q => a' (φ q)) (fun q => u' (φ q)) p := by
  have hO' : ∀ᶠ y in 𝓝 p, y ∈ φ.source ∩ φ ⁻¹' ball 0 r := (φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hp, hpr⟩
  have hc0 : ∀ y ∈ φ.source ∩ φ ⁻¹' ball 0 r, Tendsto (fun z : ℕ × X.S => g z.1 z.2) (atTop ×ˢ 𝓝 y) (𝓝 (a' (φ y))) ∧ Tendsto (fun z : ℕ × X.S => w z.1 z.2) (atTop ×ˢ 𝓝 y) (𝓝 (u' (φ y))) := fun y hy => by
    have h1 : Tendsto (fun z : ℕ × X.S => (f z.1).symm z.2) (atTop ×ˢ 𝓝 y) (𝓝 y) := (smoothConvAt_symm_id hf y).tendsto
    have h2 : Tendsto (fun z : ℕ × X.S => (z.1, φ ((f z.1).symm z.2))) (atTop ×ˢ 𝓝 y) (atTop ×ˢ 𝓝 (φ y)) := tendsto_fst.prodMk ((φ.continuousAt hy.1).tendsto.comp h1)
    have h3 : ∀ᶠ z : ℕ × X.S in atTop ×ˢ 𝓝 y, f z.1 (φ.symm (φ ((f z.1).symm z.2))) = z.2 := by
      filter_upwards [h1.eventually (φ.open_source.mem_nhds hy.1)] with z hz
      rw [φ.left_inv hz, (f z.1).apply_symm_apply]
    obtain ⟨j1, j2⟩ := hj _ hy.2
    refine ⟨(j1.comp h2).congr' ?_, (j2.comp h2).congr' ?_⟩
    · filter_upwards [h3] with z h3
      exact congrArg (g z.1) h3
    · filter_upwards [h3] with z h3
      exact congrArg (w z.1) h3
  have hhol : ∀ y ∈ φ.source ∩ φ ⁻¹' ball 0 r, CylHol J.Jtilde X.j (fun q => a' (φ q)) (fun q => u' (φ q)) y := fun y hy => cylHol_of_isPlaneCurve (S := X.S) hφ isOpen_ball hcur hy.1 hy.2 .rfl .rfl
  let X₀ : NodalSurface 0 := NodalSurface.keepMarks X ⟨Fin.elim0, fun i => i.elim0⟩
  obtain ⟨c1, c2⟩ := smoothConv_of_cylHol (X := X₀) (kk := kk) (l := atTop) J.toCylJ.smooth J.toCylJ.sq hk hh (hO'.mono hhol) (hO'.mono fun y hy => (hc0 y hy).1) (hO'.mono fun y hy => (hc0 y hy).2)
  exact ⟨c1, c2, hhol p ⟨hp, hpr⟩⟩

/-! ## 4. Convergence at a point -/

/-- **`PointLimit J` holds**: if the maps are holomorphic near a point which is not nodal, converge near it, and no area is lost there, then they converge at the point. -/
theorem pointLimit (J : H.CompatibleJ) : PointLimit J := by
  classical
  intro M Y _ _ D a u ν σ a₀ u₀ p χ Λ W hσ hp hχ hloss hconv hW hh
  obtain ⟨N, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨ħ, hħ, C, hC⟩ := IsPlaneCurve.gradient_on_disc J hΦ Λ
  obtain ⟨ρ, hρ, hν⟩ := hloss.upper (ENNReal.ofReal ħ) (ENNReal.ofReal_pos.2 hħ)
  have : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
  have hWc : connectedComponent p ∈ 𝓝 p := isOpen_connectedComponent.mem_nhds mem_connectedComponent
  have hσp : ∀ n, ∀ q ∈ connectedComponent p, σ n q = σ n p := fun n q hq => (hσ n).apply_eq_of_isPreconnected isPreconnected_connectedComponent hq mem_connectedComponent
  have hWχ : χ.source ∩ χ ⁻¹' ball 0 ρ ∈ 𝓝 p := (χ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hχ.mem, by rw [mem_preimage, hχ.zero]; exact mem_ball_self hρ⟩
  -- a neighbourhood with all properties, and the coordinates
  obtain ⟨φ, s, f, hφ, hps, h0, hφW, hs, hst, hf, hΨ⟩ := D.exists_charts hp (W := (W ∩ connectedComponent p) ∩ ((χ.source ∩ χ ⁻¹' ball 0 ρ) ∩ {q | q ≠ p → SmoothConvAt E2 ℝ atTop (fun n p => a n (D.toY n p) - σ n p) a₀ q ∧ SmoothConvAt E2 E atTop (fun n p => u n (D.toY n p)) u₀ q}))
    (inter_mem (inter_mem hW hWc) (inter_mem hWχ (eventually_nhdsWithin_iff.1 hconv)))
  have hst' : ball (0 : ℂ) s ⊆ φ.target := ball_subset_closedBall.trans hst
  let A : ℕ → ℂ → ℝ := fun n z => a n (D.toY n (f n (φ.symm z))) - σ n p
  let U : ℕ → ℂ → Q := fun n z => u n (D.toY n (f n (φ.symm z)))
  have hsub : ball (0 : ℂ) (s / 2) ⊆ ball 0 s := ball_subset_ball (by linarith)
  have hcur : ∀ᶠ n in atTop, IsPlaneCurve J (ball 0 (s / 2)) (A n) (U n) ∧ ∀ w ∈ ball (0 : ℂ) (s / 2), ‖fderiv ℝ (ambC Φ (A n) (U n)) w‖ ≤ C / (s / 2) := by
    filter_upwards [hΨ, hh.hol, hh.area, hh.energy, hν] with n ⟨Ψ, k1, k2, k3⟩ hhol harea hen hνn
    have k4 : IsPlaneCurve J (ball 0 s) (fun z => a n (Ψ.symm z)) fun z => u n (Ψ.symm z) :=
      CylHol.isPlaneCurve k1 k2 fun z hz => by rw [(k3 z hz).2]; exact hhol _ (k3 z hz).1.1.1
    have hEqA : ∀ z ∈ ball (0 : ℂ) s, A n z = a n (Ψ.symm z) - σ n p := fun z hz => by rw [(k3 z hz).2]
    have hEqU : ∀ z ∈ ball (0 : ℂ) s, U n z = u n (Ψ.symm z) := fun z hz => by rw [(k3 z hz).2]
    have himg : ∀ B ⊆ ball (0 : ℂ) s, Ψ.symm '' B ⊆ D.toY n '' W := by
      rintro B hB _ ⟨z, hz, rfl⟩
      exact ⟨_, (k3 z (hB hz)).1.1.1, (k3 z (hB hz)).2.symm⟩
    -- the area of the disc
    have hA : ∫⁻ z in ball (0 : ℂ) s, ENNReal.ofReal (omDens H (fun z => u n (Ψ.symm z)) z) < ENNReal.ofReal ħ := by
      rw [← harea Ψ k1 _ measurableSet_ball k2 (himg _ Subset.rfl)]
      set t : Set ℂ := {z ∈ ball (0 : ℂ) s | Ψ.symm z = D.toY n p} with ht
      have hts : t.Subsingleton := fun z hz w hw => Ψ.symm.injOn (k2 hz.1) (k2 hw.1) (hz.2.trans hw.2.symm)
      have ht0 : ν n (Ψ.symm '' t) = 0 := by
        rw [harea Ψ k1 t hts.measurableSet ((sep_subset _ _).trans k2) (himg _ (sep_subset _ _))]
        exact setLIntegral_measure_zero _ _ (hts.measure_zero volume)
      have hcov : Ψ.symm '' ball 0 s ⊆ neckImage D p χ n ρ ∪ Ψ.symm '' t := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨⟨-, ⟨e1, e2⟩, -⟩, e3⟩ := k3 z hz
        by_cases h1 : χ (f n (φ.symm z)) = 0
        · refine Or.inr ⟨z, ⟨hz, e3.trans (congrArg (D.toY n) ?_)⟩, rfl⟩
          rw [← χ.left_inv e1, h1, hχ.symm_zero]
        · refine Or.inl ⟨χ (f n (φ.symm z)), ⟨?_, mem_ball_zero_iff.1 e2⟩, ?_⟩
          · rw [parAt_of_notMem hp, norm_zero, zero_div]; exact norm_pos_iff.2 h1
          · exact (congrArg (D.toY n) (χ.left_inv e1)).trans e3.symm
      calc ν n (Ψ.symm '' ball 0 s) ≤ ν n (neckImage D p χ n ρ) + ν n (Ψ.symm '' t) := (measure_mono hcov).trans (measure_union_le _ _)
        _ < ENNReal.ofReal ħ := by rw [ht0, add_zero]; exact hνn
    have hgr := hC s _ _ hs k4 (fun g hg => hen Ψ k1 _ measurableSet_ball k2 (himg _ Subset.rfl) g hg) hA
    refine ⟨?_, fun w hw => ?_⟩
    · have h1 := k4.affine isOpen_ball (O' := ball 0 s) (x := 0) (t := 1) (fun w hw => by simpa using hw) (σ n p)
      exact (h1.congr isOpen_ball (fun z hz => by rw [hEqA z hz]; simp) fun z hz => by rw [hEqU z hz]; simp).mono hsub
    · have h1 : ambC Φ (A n) (U n) =ᶠ[𝓝 w] ambC Φ (fun z => a n (Ψ.symm z) - σ n p) fun z => u n (Ψ.symm z) := by
        filter_upwards [isOpen_ball.mem_nhds (hsub hw)] with z hz
        rw [ambC, ambC, hEqA z hz, hEqU z hz]
      rw [h1.fderiv_eq]; exact hgr w hw _
  -- the limits off the centre
  have hφp : ∀ z ∈ ball (0 : ℂ) s, z ≠ 0 → φ.symm z ≠ p := fun z hz hz0 e => hz0 (by rw [← φ.right_inv (hst' hz), e, h0])
  have hlim : ∀ z ∈ ball (0 : ℂ) (s / 2), z ≠ 0 → Tendsto (fun n => A n z) atTop (𝓝 (a₀ (φ.symm z))) ∧ Tendsto (fun n => U n z) atTop (𝓝 (u₀ (φ.symm z))) := fun z hz hz0 => by
    obtain ⟨c1, c2⟩ := (hφW (φ.map_target (hst' (hsub hz)))).2.2 (hφp z (hsub hz) hz0)
    have h1 : Tendsto (fun n => (n, f n (φ.symm z))) atTop (atTop ×ˢ 𝓝 (φ.symm z)) := tendsto_id.prodMk ((hf (φ.symm z)).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds))
    refine ⟨(c1.tendsto.comp h1).congr' ?_, c2.tendsto.comp h1⟩
    filter_upwards [hΨ] with n ⟨Ψ, k1, k2, k3⟩
    change a n _ - σ n (f n (φ.symm z)) = _
    rw [hσp n _ (k3 z (hsub hz)).1.1.2]
  obtain ⟨a', u', hcur', hoff, hjoint⟩ := exists_limit_across J (half_pos hs) hΦ hcur hlim
  -- the limits on the surface
  let a₁ : D.X.S → ℝ := update a₀ p (a' 0)
  let u₁ : D.X.S → Q := update u₀ p (u' 0)
  have hO : IsOpen (φ.source ∩ φ ⁻¹' ball 0 (s / 2)) := φ.isOpen_inter_preimage isOpen_ball
  have hpO : p ∈ φ.source ∩ φ ⁻¹' ball 0 (s / 2) := ⟨hps, by rw [mem_preimage, h0]; exact mem_ball_self (half_pos hs)⟩
  have hEq : ∀ q ∈ φ.source ∩ φ ⁻¹' ball 0 (s / 2), a₁ q = a' (φ q) ∧ u₁ q = u' (φ q) := fun q hq => by
    by_cases hqp : q = p
    · subst hqp; rw [h0]; exact ⟨update_self .., update_self ..⟩
    · have h1 : φ q ≠ 0 := fun e => hqp (φ.injOn hq.1 hps (e.trans h0.symm))
      have h2 := hoff _ hq.2 h1
      rw [φ.left_inv hq.1] at h2
      exact ⟨(update_of_ne hqp ..).trans h2.1.symm, (update_of_ne hqp ..).trans h2.2.symm⟩
  refine ⟨a₁, u₁, fun q hq => ⟨update_of_ne hq .., update_of_ne hq ..⟩, ?_⟩
  have hO' : ∀ᶠ y in 𝓝 p, y ∈ φ.source ∩ φ ⁻¹' ball 0 (s / 2) := hO.mem_nhds hpO
  have hhol : ∀ᶠ z : ℕ × D.X.S in atTop ×ˢ 𝓝 p, CylHol J.Jtilde (D.k z.1) (fun q => a z.1 (D.toY z.1 q) - σ z.1 p) (fun q => u z.1 (D.toY z.1 q)) z.2 := by
    filter_upwards [hh.hol.prod_mk (show ∀ᶠ q in 𝓝 p, q ∈ W from hW), D.eventually_mem_dom hp] with z ⟨h1, h2⟩ h3
    exact (CylHol.toY D h3 (h1 z.2 h2)).sub_const (σ z.1 p)
  obtain ⟨c1, c2, -⟩ := smoothConv_of_coords J D.k_lim hφ hf (g := fun n q => a n (D.toY n q) - σ n p) (w := fun n q => u n (D.toY n q)) hcur' hjoint hpO.1 hpO.2 hhol
  refine ⟨c1.congr ?_ (hO'.mono fun q hq => (hEq q hq).1), c2.congr (Eventually.of_forall fun _ => rfl) (hO'.mono fun q hq => (hEq q hq).2)⟩
  filter_upwards [tendsto_snd.eventually hWc] with z hz
  rw [hσp _ _ hz]

/-- **The added points can be forgotten.**  Let the maps be holomorphic near the marked points `i ∉ ι`, with bounded energy.  Then the presentation with the marked points `i ∈ ι` only has limit data, with the same shifts, and with limits which are changed at the forgotten points only. -/
theorem LimitData.exists_forget' {m : ℕ} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] {D : GluedSeq Y} {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {ν : ∀ n, Measure (Y n).S} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q}
    (h : LimitData (E := E) D a u ν σ a₀ u₀) (hν : ∀ n y, ν n {y} = 0) (ι : Fin m ↪ Fin M) {Λ : ℝ} (hW : ∀ i ∉ range ι, ∃ W ∈ 𝓝 (D.X.marked i), HolSeqOn J D a u ν Λ W) :
    ∃ (a₁ : D.X.S → ℝ) (u₁ : D.X.S → Q), (∀ p, (∀ i ∉ range ι, p ≠ D.X.marked i) → a₁ p = a₀ p ∧ u₁ p = u₀ p) ∧ LimitData (E := E) (D.forget ι) a u ν σ a₁ u₁ :=
  h.exists_forget (pointLimit J) hν ι hW

end SFT.Compactness
