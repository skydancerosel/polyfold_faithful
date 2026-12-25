import SFT.Building.MapBundle
import SFT.Filler.LocalAddition

/-!
# The bundle `T(ℝ × Q)` in a chart of `Q`, near a compact set

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definition 18.12 and Lectures 11.1 to 11.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

* **`ChartFrame 𝒜 κ J₀ K`**: near the compact set `K ⊂ Q` the chart `κ` and its derivative are given by smooth functions `G`, `Θ`, `Θ'` on the space `ℝ^I` in which `Q` is embedded, and
  `J̃` is `J₀` in the chart; `exists_chartFrame`.
* `Λ v = id × Θ(v) pr(v)`, `Λ' v = id × Θ'(v)`: the passage to `ℝ × ℝ^ι` and back.
* `ChartFrame.symm`: the second derivative of `Φ ∘ κ⁻¹` is symmetric; **`ChartFrame.deriv_J`**: the derivative of the equation `𝐉 Λ' = Λ' J₀`.
* **`ChartFrame.limit_eq`**: along a holomorphic cylinder the term of order zero of the operator is `½ D J₀(·) ∂_t` of the cylinder in the chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)
open SFT.Filler (chartD IsDiffeoChart)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] [DecidableEq I] {Φ : Q → I → ℝ}
  (𝒜 : Ambient J Φ) {ι : Type} [Fintype ι]

/-- `J̃` is `J₀` in the chart `κ`, at the point `q`. -/
def IsChartJ (J : H.CompatibleJ) (κ : OpenPartialHomeomorph Q (ι → ℝ)) (J₀ : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι) (q : Q) : Prop :=
  ∀ (a : ℝ) (ξ : E), J₀ (κ q) (a, chartD (F := ι → ℝ) E κ q ξ) = ((J.Jtilde q (a, ξ)).1, chartD (F := ι → ℝ) E κ q (J.Jtilde q (a, ξ)).2)

/-- **The chart `κ` and its derivative as smooth functions on the ambient space, near `K`.** -/
structure ChartFrame (κ : OpenPartialHomeomorph Q (ι → ℝ)) (J₀ : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι) (K : Set Q) where
  U : Set Q
  isOpen : IsOpen U
  subset : K ⊆ U
  source : U ⊆ κ.source
  G : (I → ℝ) → ι → ℝ
  smooth_G : ContDiff ℝ ∞ G
  G_eq : ∀ q ∈ U, G (Φ q) = κ q
  Θ : (I → ℝ) → (I → ℝ) →L[ℝ] (ι → ℝ)
  smooth_Θ : ContDiff ℝ ∞ Θ
  Θ' : (I → ℝ) → (ι → ℝ) →L[ℝ] (I → ℝ)
  smooth_Θ' : ContDiff ℝ ∞ Θ'
  inv : ∀ q ∈ U, ∀ z, Θ (Φ q) (Θ' (Φ q) z) = z
  link : ∀ q ∈ U, ∀ v : E, Θ (Φ q) (tanMap E Φ q v) = chartD (F := ι → ℝ) E κ q v
  link' : ∀ q ∈ U, ∀ v : E, Θ' (Φ q) (chartD (F := ι → ℝ) E κ q v) = tanMap E Φ q v
  tan : ∀ q ∈ U, ∀ z, ∃ v : E, Θ' (Φ q) z = tanMap E Φ q v
  der : ∀ q ∈ U, HasFDerivAt (fun y => Φ (κ.symm y)) (Θ' (Φ q)) (κ q)
  isJ : ∀ q ∈ U, IsChartJ J κ J₀ q

include 𝒜 in
theorem exists_chartFrame {κ : OpenPartialHomeomorph Q (ι → ℝ)} (hκ : IsDiffeoChart E κ) {J₀ : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι} {K : Set Q} (hK : IsCompact K) (hKs : K ⊆ κ.source)
    (hJ : ∀ q ∈ K, ∀ᶠ q' in 𝓝 q, IsChartJ J κ J₀ q') : Nonempty (ChartFrame (J := J) (Φ := Φ) κ J₀ K) := by
  have hΦ := 𝒜.emb
  obtain ⟨U, Θ, Θ', hU, hKU, hUs, s1, s2, h1, h2, h3, h4⟩ := SFT.Filler.exists_chartLink hΦ hκ hK hKs
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨⟨∅, isOpen_empty, fun q _ => (hQ.false q).elim, empty_subset _, 0, contDiff_const, by simp, 0, contDiff_const, 0, contDiff_const, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction hΦ
  set O' : Set (I → ℝ) := O ∩ π ⁻¹' κ.source with hO'
  have hO'o : IsOpen O' := a3.continuousOn.isOpen_inter_preimage hO κ.open_source
  have hKO : Φ '' K ⊆ O' := by rintro _ ⟨q, hq, rfl⟩; exact ⟨a1 q, by change π (Φ q) ∈ κ.source; rw [a2]; exact hKs hq⟩
  obtain ⟨χ, O₁, b1, b2, b3, b4, b5, b6, -⟩ := exists_contDiff_cutoff (hK.image hΦ.contMDiff.continuous).isClosed hO'o hKO
  have c1 : ContDiffOn ℝ ∞ (fun z => κ (π z)) O' := (hκ.smooth.comp (a3.mono inter_subset_left) fun z hz => hz.2).contDiffOn
  refine ⟨⟨U ∩ Φ ⁻¹' O₁ ∩ interior {q | IsChartJ J κ J₀ q}, (hU.inter (b2.preimage hΦ.contMDiff.continuous)).inter isOpen_interior,
    fun q hq => ⟨⟨hKU hq, b3 (mem_image_of_mem _ hq)⟩, mem_interior_iff_mem_nhds.2 (hJ q hq)⟩, fun q hq => hUs hq.1.1, fun z => χ z • κ (π z), contDiff_cutoff_smul b1 hO'o b6 c1,
    fun q hq => ?_, Θ, s1, Θ', s2, fun q hq => h3 q hq.1.1, fun q hq => h1 q hq.1.1, fun q hq => h2 q hq.1.1, fun q hq => h4 q hq.1.1, fun q hq => ?_,
    fun q hq => interior_subset hq.2⟩⟩
  · rw [b5 _ hq.1.2, one_smul, a2]
  · have hs := hUs hq.1.1
    have g1 : DifferentiableAt ℝ (fun y => Φ (κ.symm y)) (κ q) :=
      (((hΦ.contMDiff.comp_contMDiffOn hκ.smooth_symm).contDiffOn).contDiffAt (κ.open_target.mem_nhds (κ.map_source hs))).differentiableAt (by simp)
    have e : fderiv ℝ (fun y => Φ (κ.symm y)) (κ q) = Θ' (Φ q) := ContinuousLinearMap.ext fun z => by
      obtain ⟨v, hv⟩ := h4 q hq.1.1 z
      have hz : z = chartD (F := ι → ℝ) E κ q v := by rw [← h1 q hq.1.1, ← hv, h3 q hq.1.1]
      have e1 := (hκ.fderiv_emb_symm hΦ hs z).trans (congrArg (tanMap E Φ q) ((congrArg _ hz).trans ((hκ.chartD_symm hs).2 v)))
      rw [e1, hv]
    rw [← e]; exact g1.hasFDerivAt

namespace ChartFrame

variable {𝒜} {κ : OpenPartialHomeomorph Q (ι → ℝ)} {J₀ : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι} {K : Set Q} (C : ChartFrame (J := J) (Φ := Φ) κ J₀ K)

/-- `id × Θ'(v) : ℝ × ℝ^ι → ℝ × ℝ^I`. -/
def Λ' (v : I → ℝ) : Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ) := idProd (C.Θ' v)

variable (𝒜) in
/-- `id × Θ(v) pr(v) : ℝ × ℝ^I → ℝ × ℝ^ι`. -/
def Λ (v : I → ℝ) : ℝ × (I → ℝ) →L[ℝ] Orbit.Tgt ι := idProd (C.Θ v) ∘L 𝒜.aP v

lemma smooth_Λ' : ContDiff ℝ ∞ C.Λ' := contDiff_iff_contDiffAt.2 fun _ => contDiffAt_idProd C.smooth_Θ'.contDiffAt

variable (𝒜) in
lemma smooth_Λ : ContDiff ℝ ∞ (C.Λ 𝒜) := (contDiff_iff_contDiffAt.2 fun _ => contDiffAt_idProd C.smooth_Θ.contDiffAt).clm_comp 𝒜.contDiff_aP

variable {q : Q} (hq : q ∈ C.U)
include hq

variable (𝒜) in
lemma aP_Λ' (z : Orbit.Tgt ι) : 𝒜.aP (Φ q) (C.Λ' (Φ q) z) = C.Λ' (Φ q) z := by
  obtain ⟨v, hv⟩ := C.tan q hq z.2
  rw [Λ', idProd_apply, hv]; exact 𝒜.aP_tv z.1 v

variable (𝒜) in
lemma Λ_Λ' (z : Orbit.Tgt ι) : C.Λ 𝒜 (Φ q) (C.Λ' (Φ q) z) = z := by
  rw [Λ, ContinuousLinearMap.comp_apply, C.aP_Λ' 𝒜 hq, Λ', idProd_apply, idProd_apply, C.inv q hq]

variable (𝒜) in
lemma Λ'_Λ (w : ℝ × (I → ℝ)) : C.Λ' (Φ q) (C.Λ 𝒜 (Φ q) w) = 𝒜.aP (Φ q) w := by
  obtain ⟨a, ξ, h⟩ := 𝒜.exists_tv (q := q) w
  rw [Λ, ContinuousLinearMap.comp_apply, h, Λ', Ambient.tv, idProd_apply, idProd_apply, C.link q hq, C.link' q hq]

variable (𝒜) in
/-- `𝐉 Λ' = Λ' J₀`. -/
lemma A_Λ' (z : Orbit.Tgt ι) : 𝒜.A (Φ q) (C.Λ' (Φ q) z) = C.Λ' (Φ q) (J₀ (κ q) z) := by
  obtain ⟨v, hv⟩ := C.tan q hq z.2
  have hz : z.2 = chartD (F := ι → ℝ) E κ q v := by rw [← C.link q hq, ← hv, C.inv q hq]
  have h1 : J₀ (κ q) z = ((J.Jtilde q (z.1, v)).1, chartD (F := ι → ℝ) E κ q (J.Jtilde q (z.1, v)).2) := by
    rw [← C.isJ q hq z.1 v, ← hz]
  rw [h1, Λ', idProd_apply, idProd_apply, hv, C.link' q hq]
  exact 𝒜.ext_A q z.1 v

variable (𝒜) in
lemma Λ_aK (z : Orbit.Tgt ι) : C.Λ 𝒜 (Φ q) (𝒜.aK (Φ q) (C.Λ' (Φ q) z)) = J₀ (κ q) z := by
  rw [𝒜.aK_of (C.aP_Λ' 𝒜 hq z), C.A_Λ' 𝒜 hq, C.Λ_Λ' 𝒜 hq]

/-- `(Φ ∘ κ⁻¹)' = Θ' ∘ Φ ∘ κ⁻¹` near `κ(q)`. -/
lemma eventually_der : ∀ᶠ y in 𝓝 (κ q), κ.symm y ∈ C.U ∧ κ (κ.symm y) = y ∧ HasFDerivAt (fun y => Φ (κ.symm y)) (C.Θ' (Φ (κ.symm y))) y := by
  have hs := C.source hq
  have h1 : Tendsto κ.symm (𝓝 (κ q)) (𝓝 q) := by
    have := κ.continuousAt_symm (κ.map_source hs)
    rwa [ContinuousAt, κ.left_inv hs] at this
  filter_upwards [h1.eventually (C.isOpen.mem_nhds hq), κ.open_target.mem_nhds (κ.map_source hs)] with y hy hyt
  have h2 := C.der _ hy
  rw [κ.right_inv hyt] at h2
  exact ⟨hy, κ.right_inv hyt, h2⟩

lemma hasFDerivAt_Ψ : HasFDerivAt (fun y => Φ (κ.symm y)) (C.Θ' (Φ q)) (κ q) := C.der q hq

/-- **The second derivative of `Φ ∘ κ⁻¹` is symmetric.** -/
theorem symm (z z' : ι → ℝ) : fderiv ℝ C.Θ' (Φ q) (C.Θ' (Φ q) z) z' = fderiv ℝ C.Θ' (Φ q) (C.Θ' (Φ q) z') z := by
  have hs := C.source hq
  have h1 : fderiv ℝ (fun y => Φ (κ.symm y)) =ᶠ[𝓝 (κ q)] fun y => C.Θ' (Φ (κ.symm y)) := (C.eventually_der hq).mono fun y hy => hy.2.2.fderiv
  have e0 : Φ (κ.symm (κ q)) = Φ q := by rw [κ.left_inv hs]
  have h2 : HasFDerivAt C.Θ' (fderiv ℝ C.Θ' (Φ q)) (Φ (κ.symm (κ q))) := by rw [e0]; exact (C.smooth_Θ'.differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt (fderiv ℝ fun y => Φ (κ.symm y)) (fderiv ℝ C.Θ' (Φ q) ∘L C.Θ' (Φ q)) (κ q) := (h2.comp (κ q) (C.der q hq)).congr_of_eventuallyEq h1
  exact second_derivative_symmetric_of_eventually ((C.eventually_der hq).mono fun y hy => by rw [hy.2.2.fderiv]; exact hy.2.2) h3 z z'

variable (𝒜) in
/-- **The derivative of `𝐉 Λ' = Λ' J₀`** at a vector `(0, v)` with `J₀ (0, v) ∈ ℝ × 0`. -/
theorem deriv_J (hJ : ContDiff ℝ ∞ J₀) {v : ι → ℝ} (hv : (J₀ (κ q) (0, v)).2 = 0) (z : Orbit.Tgt ι) :
    C.Λ' (Φ q) (fderiv ℝ J₀ (κ q) z.2 (0, v)) = 𝒜.dA (Φ q) (C.Λ' (Φ q) z) (C.Λ' (Φ q) (0, v)) + 𝒜.A (Φ q) (0, fderiv ℝ C.Θ' (Φ q) (C.Θ' (Φ q) v) z.2) := by
  have hs := C.source hq
  have e0 : Φ (κ.symm (κ q)) = Φ q := by rw [κ.left_inv hs]
  have d0 := C.der q hq
  have d1 : HasFDerivAt C.Λ' (fderiv ℝ C.Λ' (Φ q)) (Φ (κ.symm (κ q))) := by rw [e0]; exact (C.smooth_Λ'.differentiable (by simp) _).hasFDerivAt
  have d2 : HasFDerivAt 𝒜.A (fderiv ℝ 𝒜.A (Φ q)) (Φ (κ.symm (κ q))) := by rw [e0]; exact 𝒜.hasFDerivAt_A _
  have d3 := (d1.comp (κ q) d0).clm_apply (((hJ.differentiable (by simp) (κ q)).hasFDerivAt).clm_apply (hasFDerivAt_const ((0 : ℝ), v) (κ q)))
  have d4 := (d2.comp (κ q) d0).clm_apply ((d1.comp (κ q) d0).clm_apply (hasFDerivAt_const ((0 : ℝ), v) (κ q)))
  have h1 : (fun y => C.Λ' (Φ (κ.symm y)) (J₀ y (0, v))) =ᶠ[𝓝 (κ q)] fun y => 𝒜.A (Φ (κ.symm y)) (C.Λ' (Φ (κ.symm y)) (0, v)) := (C.eventually_der hq).mono fun y hy => by
    have := C.A_Λ' 𝒜 hy.1 (0, v)
    rw [hy.2.1] at this; exact this.symm
  have h2 := congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ × (I → ℝ) => L z.2) (d3.unique (d4.congr_of_eventuallyEq h1))
  have dΛ : ∀ (w : I → ℝ) (z : Orbit.Tgt ι), fderiv ℝ C.Λ' (Φ q) w z = (0, fderiv ℝ C.Θ' (Φ q) w z.2) := fun w z => by
    have g1 := ((C.smooth_Λ'.differentiable (by simp) (Φ q)).hasFDerivAt).clm_apply (hasFDerivAt_const z (Φ q))
    have g2 := (hasFDerivAt_const z.1 (Φ q)).prodMk (((C.smooth_Θ'.differentiable (by simp) (Φ q)).hasFDerivAt).clm_apply (hasFDerivAt_const z.2 (Φ q)))
    have g3 : (fun v => C.Λ' v z) = fun v => (z.1, C.Θ' v z.2) := funext fun v => idProd_apply _ _
    rw [g3] at g1
    simpa using congrArg (fun L : (I → ℝ) →L[ℝ] ℝ × (I → ℝ) => L w) (g1.unique g2)
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, zero_add, comp_apply, κ.left_inv hs, dΛ, hv] at h2
  have h3 : ((0 : ℝ), (0 : I → ℝ)) = 0 := rfl
  rw [h3, add_zero, C.symm hq] at h2
  rw [h2, add_comm, 𝒜.dA_apply, show (C.Λ' (Φ q) z).2 = C.Θ' (Φ q) z.2 by rw [Λ', idProd_apply]]

omit hq in
/-- **The limit of the term of order zero in the chart.**  Along the holomorphic cylinder `(A s + c, q(t))` the operator is `½ (∂_s + J₀ ∂_t + D J₀(·) ∂_t(κ ∘ q))`. -/
theorem limit_eq (hJ : ContDiff ℝ ∞ J₀) {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q}
    (h1 : CylEndAt W J.Jtilde a u x φ A c q) (hU : ∀ t, q t ∈ C.U) (t : ℝ) (z : Orbit.Tgt ι) :
    (1 / 2 : ℝ) • C.Λ 𝒜 (Φ (q t)) (𝒜.aK (Φ (q t)) (deriv (fun t => C.Λ' (Φ (q t))) t z)) +
        C.Λ 𝒜 (Φ (q t)) (𝒜.zB (Φ (q t)) ((A, 0), (0, deriv (fun t => Φ (q t)) t)) (C.Λ' (Φ (q t)) z)) =
      (1 / 2 : ℝ) • fderiv ℝ J₀ (C.G (Φ (q t))) z.2 (0, deriv (fun t => C.G (Φ (q t))) t) := by
  have hl := h1.smooth_loop 𝒜
  have d0 : HasDerivAt (fun t => Φ (q t)) (deriv (fun t => Φ (q t)) t) t := (hl.differentiable (by simp) t).hasDerivAt
  have d1 : HasDerivAt (fun t => C.G (Φ (q t))) (deriv (fun t => C.G (Φ (q t))) t) t := ((C.smooth_G.comp hl).differentiable (by simp) t).hasDerivAt
  set w' := deriv (fun t => Φ (q t)) t with hw'
  set v := deriv (fun t => C.G (Φ (q t))) t with hv
  have hq := hU t
  have hG : C.G (Φ (q t)) = κ (q t) := C.G_eq _ hq
  -- `w' = Θ' v`
  have e1 : C.Θ' (Φ (q t)) v = w' := by
    have g1 : HasFDerivAt (fun y => Φ (κ.symm y)) (C.Θ' (Φ (q t))) (C.G (Φ (q t))) := by rw [hG]; exact C.der _ hq
    have g2 := g1.comp_hasDerivAt t d1
    have g3 : ((fun y => Φ (κ.symm y)) ∘ fun t => C.G (Φ (q t))) = fun t => Φ (q t) := funext fun t => by
      rw [comp_apply, C.G_eq _ (hU t), κ.left_inv (C.source (hU t))]
    rw [g3] at g2
    exact g2.unique d0
  have e2 : C.Λ' (Φ (q t)) (0, v) = (0, w') := by rw [Λ', idProd_apply, e1]
  -- `J₀ (0, v) = (-A, 0)`
  have e3 : (J₀ (κ (q t)) (0, v)).2 = 0 := by
    have g1 := C.A_Λ' 𝒜 hq (0, v)
    rw [e2, eq_neg_of_add_eq_zero_right (h1.eq_amb 𝒜 t)] at g1
    have g2 := congrArg (C.Λ 𝒜 (Φ (q t))) g1
    rw [C.Λ_Λ' 𝒜 hq] at g2
    rw [← g2, map_neg, Λ, ContinuousLinearMap.comp_apply, Ambient.aP, idProd_apply, idProd_apply]
    simp
  have e4 := C.deriv_J 𝒜 hq hJ e3 z
  -- the derivative of `Λ'`
  have d2 : HasDerivAt (fun t => C.Λ' (Φ (q t))) (fderiv ℝ C.Λ' (Φ (q t)) w') t := ((C.smooth_Λ'.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t d0
  have d3 := d2.clm_apply (hasDerivAt_const t z)
  rw [map_zero, add_zero] at d3
  have e5 : fderiv ℝ C.Λ' (Φ (q t)) w' z = (0, fderiv ℝ C.Θ' (Φ (q t)) w' z.2) := by
    have g1 := ((C.smooth_Λ'.differentiable (by simp) (Φ (q t))).hasFDerivAt).clm_apply (hasFDerivAt_const z (Φ (q t)))
    have g2 := (hasFDerivAt_const z.1 (Φ (q t))).prodMk (((C.smooth_Θ'.differentiable (by simp) (Φ (q t))).hasFDerivAt).clm_apply (hasFDerivAt_const z.2 (Φ (q t))))
    have g3 : (fun v => C.Λ' v z) = fun v => (z.1, C.Θ' v z.2) := funext fun v => idProd_apply _ _
    rw [g3] at g1
    simpa using congrArg (fun L : (I → ℝ) →L[ℝ] ℝ × (I → ℝ) => L w') (g1.unique g2)
  -- the derivative of `P Λ' z = Λ' z`
  have e6 : 𝒜.dP (Φ (q t)) (0, w') (C.Λ' (Φ (q t)) z) + 𝒜.aP (Φ (q t)) (fderiv ℝ C.Λ' (Φ (q t)) w' z) = fderiv ℝ C.Λ' (Φ (q t)) w' z := by
    have g2 : HasDerivAt (fun t => 𝒜.aP (Φ (q t))) (fderiv ℝ 𝒜.aP (Φ (q t)) w') t := 
      HasFDerivAt.comp_hasDerivAt (l := 𝒜.aP) (f := fun t => Φ (q t)) t (𝒜.hasFDerivAt_aP (Φ (q t))) d0
    have g3 := g2.clm_apply d3
    rw [show (fun t => 𝒜.aP (Φ (q t)) (C.Λ' (Φ (q t)) z)) = fun t => C.Λ' (Φ (q t)) z from funext fun t => C.aP_Λ' 𝒜 (hU t) z] at g3
    exact g3.unique d3
  have hT : 𝒜.aP (Φ (q t)) ((A, 0) : ℝ × (I → ℝ)) = (A, 0) := by
    have h3 := 𝒜.aP_tv (q := q t) A (0 : E)
    rwa [Ambient.tv, map_zero] at h3
  have e7 := Ambient.zB_eq 𝒜 (q := q t) (T := ((A, 0) : ℝ × (I → ℝ))) (w := ((0 : ℝ), w')) (h := C.Λ' (Φ (q t)) z) hT (h1.tan_deriv 𝒜 t) (h1.eq_amb 𝒜 t) (C.aP_Λ' 𝒜 hq z)
  have hLP : ∀ w, C.Λ 𝒜 (Φ (q t)) (𝒜.aP (Φ (q t)) w) = C.Λ 𝒜 (Φ (q t)) w := fun w => by
    rw [Λ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, 𝒜.aP_aP]
  rw [e7, d2.deriv, map_smul, ← smul_add, 𝒜.zA_apply, hLP, ← map_add]
  congr 1
  have e8 : 𝒜.aK (Φ (q t)) (fderiv ℝ C.Λ' (Φ (q t)) w' z) = 𝒜.A (Φ (q t)) (𝒜.aP (Φ (q t)) (fderiv ℝ C.Λ' (Φ (q t)) w' z)) := rfl
  rw [e8, ← add_assoc, ← map_add, add_comm (𝒜.aP _ _), e6, e5, hG, ← C.Λ_Λ' 𝒜 hq (fderiv ℝ J₀ (κ (q t)) z.2 (0, v)), e4, e2, e1, add_comm]

end ChartFrame

end SFT
