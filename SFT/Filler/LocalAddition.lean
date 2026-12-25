import SFT.Fredholm.LinearizedMap

/-!
# Maps `(q, v) ↦ q + v` near an embedded manifold which are linear in given charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 11.1; *Polyfold and SFT Notes II* (arXiv 1808.04939),
Proposition 3.9 and Section 3.8.

`Φ : Q → ℝ^ι` is a proper embedding, `κ_i`, `i ∈ I`, are finitely many charts of `Q`, `K_i` compact subsets of their domains. The charts may overlap.

* **`exists_chartLink`**: smooth functions `Θ`, `Θ'` on `ℝ^ι` with values in the linear maps, with `Θ(Φ q) DΦ(q) = Dκ(q)` and `Θ'(Φ q) Dκ(q) = DΦ(q)` for `q` near `K`.
* `LocAdd Φ U`: a smooth map `G(z, w)`, defined near the points `(Φ q, 0)`, `q ∈ U`, with values in `Φ(Q)` for tangent vectors `w`, `G(Φ q, 0) = Φ q`, and with the
  derivative `id` in the tangent directions. **`LocAdd.exists_ofChart`**: the map `(q, v) ↦ κ⁻¹(κ(q) + Dκ v)`.
* **`FibreAdd Φ I`**: a smooth map `e(c, z, w)` with parameters `c ∈ ℝ^I` with these properties for all `c`. **`exists_fibreAdd`**: for given `G_i` on `U_i` there is one which is
  `G_i` for `c = e_i`, `q ∈ K_i` and small `w`.
* **`FibreAdd.exists_ball`**: the values are in `Φ(Q)` for small `w`, uniformly for `(c, q)` in a compact set.
* **`FibreAdd.exists_inverse`**: the inverse of `w ↦ e(c, Φ q, w)`, `w` tangent, is a smooth map on a neighbourhood of the points `(c, Φ q, Φ q)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open SFT.Fredholm (tanMap)

noncomputable section

namespace SFT.Filler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {ι : Type} [Fintype ι] {Φ : Q → ι → ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-! ## 1. The derivative of a chart in the ambient space -/

variable (E) in
/-- The derivative of a chart of `Q`, as a linear map on `E = T_q Q`. -/
def chartD (κ : OpenPartialHomeomorph Q F) (q : Q) : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) κ q

variable (E) in
/-- `κ` is a diffeomorphism onto its image. -/
structure IsDiffeoChart (κ : OpenPartialHomeomorph Q F) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ κ κ.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ κ.symm κ.target

lemma hasMFDerivAt_emb (hΦ : IsProperEmbedding E Φ) (q : Q) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ q (tanMap E Φ q) :=
  ((hΦ.contMDiff q).mdifferentiableAt (by simp)).hasMFDerivAt

namespace IsDiffeoChart

variable {κ : OpenPartialHomeomorph Q F} (hκ : IsDiffeoChart E κ) {q : Q}
include hκ

lemma hasMFDerivAt (hq : q ∈ κ.source) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) κ q (chartD (F := F) E κ q) :=
  ((hκ.smooth.contMDiffAt (κ.open_source.mem_nhds hq)).mdifferentiableAt (by simp)).hasMFDerivAt

/-- `κ` is an open embedding, so its derivative is onto. -/
lemma chartD_symm (hq : q ∈ κ.source) :
    (∀ z, chartD (F := F) E κ q ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) κ.symm (κ q) : F →L[ℝ] E) z) = z) ∧
      ∀ v : E, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) κ.symm (κ q) : F →L[ℝ] E) (chartD (F := F) E κ q v) = v := by
  have a1 := ((hκ.smooth_symm.contMDiffAt (κ.open_target.mem_nhds (κ.map_source hq))).mdifferentiableAt (by simp)).hasMFDerivAt
  have a2 := hκ.hasMFDerivAt hq
  constructor
  · intro z
    have a2' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) κ (κ.symm (κ q)) (chartD (F := F) E κ (κ.symm (κ q))) := hκ.hasMFDerivAt (by rwa [κ.left_inv hq])
    have a3 : κ ∘ κ.symm =ᶠ[𝓝 (κ q)] id := by
      filter_upwards [κ.open_target.mem_nhds (κ.map_source hq)] with x hx using κ.right_inv hx
    have a4 := hasMFDerivAt_unique ((a2'.comp (κ q) a1).congr_of_eventuallyEq a3.symm) (hasMFDerivAt_id (κ q))
    have a5 : (chartD (F := F) E κ (κ.symm (κ q))) ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) κ.symm (κ q) : F →L[ℝ] E) z) = z :=
      congrArg (fun L : F →L[ℝ] F => L z) a4
    rwa [κ.left_inv hq] at a5
  · intro v
    have a3 : κ.symm ∘ κ =ᶠ[𝓝 q] id := by
      filter_upwards [κ.open_source.mem_nhds hq] with x hx using κ.left_inv hx
    have a4 := hasMFDerivAt_unique ((a1.comp q a2).congr_of_eventuallyEq a3.symm) (hasMFDerivAt_id q)
    exact congrArg (fun L : E →L[ℝ] E => L v) a4

omit [FiniteDimensional ℝ F] in
lemma fderiv_emb_symm (hΦ : IsProperEmbedding E Φ) (hq : q ∈ κ.source) (z : F) : fderiv ℝ (fun y => Φ (κ.symm y)) (κ q) z =
    tanMap E Φ q ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) κ.symm (κ q) : F →L[ℝ] E) z) := by
  have g1 := ((hκ.smooth_symm.contMDiffAt (κ.open_target.mem_nhds (κ.map_source hq))).mdifferentiableAt (by simp)).hasMFDerivAt
  have g2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ (κ.symm (κ q)) (tanMap E Φ (κ.symm (κ q))) := hasMFDerivAt_emb hΦ _
  let T : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) κ.symm (κ q)
  let T' : F →L[ℝ] (ι → ℝ) := (tanMap E Φ (κ.symm (κ q))).comp T
  have g0 : HasFDerivAt (fun y => Φ (κ.symm y)) T' (κ q) := (g2.comp (κ q) g1).hasFDerivAt
  have g3 : fderiv ℝ (fun y => Φ (κ.symm y)) (κ q) = T' := g0.fderiv
  have g4 : fderiv ℝ (fun y => Φ (κ.symm y)) (κ q) z = tanMap E Φ (κ.symm (κ q)) ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) κ.symm (κ q) : F →L[ℝ] E) z) :=
    congrArg (fun L : F →L[ℝ] (ι → ℝ) => L z) g3
  rwa [κ.left_inv hq] at g4

end IsDiffeoChart

/-- **The passage from `DΦ(T_q Q)` to a chart**, as smooth functions on the ambient space. -/
theorem exists_chartLink (hΦ : IsProperEmbedding E Φ) {κ : OpenPartialHomeomorph Q F} (hκ : IsDiffeoChart E κ) {K : Set Q} (hK : IsCompact K) (hKs : K ⊆ κ.source) :
    ∃ (U : Set Q) (Θ : (ι → ℝ) → (ι → ℝ) →L[ℝ] F) (Θ' : (ι → ℝ) → F →L[ℝ] (ι → ℝ)), IsOpen U ∧ K ⊆ U ∧ U ⊆ κ.source ∧ ContDiff ℝ ∞ Θ ∧ ContDiff ℝ ∞ Θ' ∧
      (∀ q ∈ U, ∀ v : E, Θ (Φ q) (tanMap E Φ q v) = chartD (F := F) E κ q v) ∧ (∀ q ∈ U, ∀ v : E, Θ' (Φ q) (chartD (F := F) E κ q v) = tanMap E Φ q v) ∧
      (∀ q ∈ U, ∀ z, Θ (Φ q) (Θ' (Φ q) z) = z) ∧ ∀ q ∈ U, ∀ z, ∃ v : E, Θ' (Φ q) z = tanMap E Φ q v := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact ⟨∅, 0, 0, isOpen_empty, empty_subset _, empty_subset _, contDiff_const, contDiff_const, by simp, by simp, by simp, by simp⟩
  have : Nonempty Q := ⟨q₀⟩
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction hΦ
  have hπc : ContinuousOn π O := a3.continuousOn
  set O' : Set (ι → ℝ) := O ∩ π ⁻¹' κ.source with hO'
  have hO'o : IsOpen O' := hπc.isOpen_inter_preimage hO κ.open_source
  have hKO : Φ '' K ⊆ O' := by rintro _ ⟨q, hq, rfl⟩; exact ⟨a1 q, by change π (Φ q) ∈ κ.source; rw [a2]; exact hKs hq⟩
  obtain ⟨χ, O₁, b1, b2, b3, b4, b5, b6, -⟩ := exists_contDiff_cutoff (hK.image hΦ.contMDiff.continuous).isClosed hO'o hKO
  have c1 : ContDiffOn ℝ ∞ (fun z => κ (π z)) O' := (hκ.smooth.comp (a3.mono inter_subset_left) fun z hz => hz.2).contDiffOn
  have c2 : ContDiffOn ℝ ∞ (fderiv ℝ fun z => κ (π z)) O' := c1.fderiv_of_isOpen hO'o (by simp)
  have d1 : ContDiffOn ℝ ∞ (fun y => Φ (κ.symm y)) κ.target := (hΦ.contMDiff.comp_contMDiffOn hκ.smooth_symm).contDiffOn
  have d2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun y => Φ (κ.symm y)) (κ (π z))) O' :=
    (d1.fderiv_of_isOpen κ.open_target (by simp)).comp c1 fun z hz => κ.map_source hz.2
  have hU : ∀ q, Φ q ∈ O₁ → q ∈ κ.source := fun q hq => by have := (b4 hq).2; change π (Φ q) ∈ κ.source at this; rwa [a2] at this
  have e1 : ∀ q, Φ q ∈ O₁ → ∀ v : E, χ (Φ q) • fderiv ℝ (fun z => κ (π z)) (Φ q) (tanMap E Φ q v) = chartD (F := F) E κ q v := fun q hq v => by
    rw [b5 _ hq, one_smul]
    have f1 : HasFDerivAt (fun z => κ (π z)) (fderiv ℝ (fun z => κ (π z)) (Φ q)) (Φ q) :=
      ((c1.contDiffAt (hO'o.mem_nhds (b4 hq))).differentiableAt (by simp)).hasFDerivAt
    have f2 := f1.hasMFDerivAt.comp q (hasMFDerivAt_emb hΦ q)
    have f3 : (fun z => κ (π z)) ∘ Φ = κ := funext fun q => congrArg κ (a2 q)
    rw [f3] at f2
    exact congrArg (fun L : E →L[ℝ] F => L v) (hasMFDerivAt_unique f2 (hκ.hasMFDerivAt (hU q hq)))
  have e2 : ∀ q, Φ q ∈ O₁ → ∀ z, χ (Φ q) • fderiv ℝ (fun y => Φ (κ.symm y)) (κ (π (Φ q))) z =
      tanMap E Φ q ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) κ.symm (κ q) : F →L[ℝ] E) z) := fun q hq z => by
    rw [b5 _ hq, one_smul, a2]
    exact hκ.fderiv_emb_symm hΦ (hU q hq) z
  refine ⟨Φ ⁻¹' O₁, fun z => χ z • fderiv ℝ (fun z => κ (π z)) z, fun z => χ z • fderiv ℝ (fun y => Φ (κ.symm y)) (κ (π z)), b2.preimage hΦ.contMDiff.continuous,
    fun q hq => b3 (mem_image_of_mem _ hq), fun q hq => hU q hq, contDiff_cutoff_smul b1 hO'o b6 c2, contDiff_cutoff_smul b1 hO'o b6 d2, fun q hq v => e1 q hq v,
    fun q hq v => (e2 q hq _).trans (by rw [(hκ.chartD_symm (hU q hq)).2]), fun q hq z => ?_, fun q hq z => ⟨_, e2 q hq z⟩⟩
  have h1 := e2 q hq z
  simp only [_root_.smul_apply] at h1 ⊢
  rw [h1]
  exact (e1 q hq _).trans ((hκ.chartD_symm (hU q hq)).1 z)

/-! ## 2. Local additions -/

variable (E Φ) in
/-- **A map `G(z, w)` near the points `(Φ q, 0)`, `q ∈ U`**, with values in `Φ(Q)` for tangent vectors `w`, the value `Φ q` at `(Φ q, 0)`, and the derivative `id` there in the
tangent directions. -/
structure LocAdd (U : Set Q) where
  G : (ι → ℝ) × (ι → ℝ) → ι → ℝ
  dom : Set ((ι → ℝ) × (ι → ℝ))
  isOpen : IsOpen dom
  smooth : ContDiffOn ℝ ∞ G dom
  mem : ∀ q ∈ U, (Φ q, 0) ∈ dom
  zero : ∀ q ∈ U, G (Φ q, 0) = Φ q
  range : ∀ q ∈ U, ∀ v : E, (Φ q, tanMap E Φ q v) ∈ dom → G (Φ q, tanMap E Φ q v) ∈ range Φ
  deriv : ∀ q ∈ U, ∀ v : E, fderiv ℝ G (Φ q, 0) (0, tanMap E Φ q v) = tanMap E Φ q v

/-- **The addition of a chart**, `(q, v) ↦ κ⁻¹(κ(q) + Dκ(q) v)`. -/
theorem LocAdd.exists_ofChart (hΦ : IsProperEmbedding E Φ) {κ : OpenPartialHomeomorph Q F} (hκ : IsDiffeoChart E κ) {K : Set Q} (hK : IsCompact K) (hKs : K ⊆ κ.source) :
    ∃ (U : Set Q) (A : LocAdd E Φ U), IsOpen U ∧ K ⊆ U ∧ U ⊆ κ.source ∧ (∀ q ∈ U, ∀ v : E, (Φ q, tanMap E Φ q v) ∈ A.dom → κ q + chartD (F := F) E κ q v ∈ κ.target) ∧
      ∀ q ∈ U, ∀ v : E, A.G (Φ q, tanMap E Φ q v) = Φ (κ.symm (κ q + chartD (F := F) E κ q v)) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact ⟨∅, ⟨0, ∅, isOpen_empty, contDiffOn_const, by simp, by simp, by simp, by simp⟩, isOpen_empty, empty_subset _, empty_subset _, by simp, by simp⟩
  have : Nonempty Q := ⟨q₀⟩
  obtain ⟨U, Θ, Θ', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := exists_chartLink hΦ hκ hK hKs
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction hΦ
  have hO'o : IsOpen (O ∩ π ⁻¹' κ.source) := a3.continuousOn.isOpen_inter_preimage hO κ.open_source
  have c1 : ContDiffOn ℝ ∞ (fun z => κ (π z)) (O ∩ π ⁻¹' κ.source) := (hκ.smooth.comp (a3.mono inter_subset_left) fun z hz => hz.2).contDiffOn
  let g : (ι → ℝ) × (ι → ℝ) → F := fun p => κ (π p.1) + Θ p.1 p.2
  have hg : ContDiffOn ℝ ∞ g ((O ∩ π ⁻¹' κ.source) ×ˢ univ) :=
    (c1.comp contDiff_fst.contDiffOn fun p hp => hp.1).add ((b4.comp contDiff_fst).clm_apply contDiff_snd).contDiffOn
  have d1 : ContDiffOn ℝ ∞ (fun y => Φ (κ.symm y)) κ.target := (hΦ.contMDiff.comp_contMDiffOn hκ.smooth_symm).contDiffOn
  have hg0 : ∀ q ∈ U, ∀ v : E, g (Φ q, tanMap E Φ q v) = κ q + chartD (F := F) E κ q v := fun q hq v => by
    change κ (π (Φ q)) + Θ (Φ q) _ = _; rw [a2, b6 q hq]
  have hg1 : ∀ q ∈ U, g (Φ q, 0) = κ q := fun q hq => by simpa using hg0 q hq 0
  have hopen : IsOpen ((O ∩ π ⁻¹' κ.source) ×ˢ univ ∩ g ⁻¹' κ.target) := hg.continuousOn.isOpen_inter_preimage (hO'o.prod isOpen_univ) κ.open_target
  have hmem : ∀ q ∈ U, (Φ q, (0 : ι → ℝ)) ∈ (O ∩ π ⁻¹' κ.source) ×ˢ univ ∩ g ⁻¹' κ.target := fun q hq =>
    ⟨⟨⟨a1 q, by change π (Φ q) ∈ κ.source; rw [a2]; exact b3 hq⟩, mem_univ _⟩, by change g (Φ q, 0) ∈ κ.target; rw [hg1 q hq]; exact κ.map_source (b3 hq)⟩
  refine ⟨U, ⟨fun p => Φ (κ.symm (g p)), _, hopen, d1.comp (hg.mono inter_subset_left) fun p hp => hp.2, hmem, fun q hq => ?_, fun q hq v _ => mem_range_self _,
    fun q hq v => ?_⟩, b1, b2, b3, fun q hq v h => ?_, fun q hq v => congrArg (fun y => Φ (κ.symm y)) (hg0 q hq v)⟩
  · rw [hg1 q hq, κ.left_inv (b3 hq)]
  · -- the derivative
    have e1 : ContDiffAt ℝ ∞ g (Φ q, 0) := hg.contDiffAt ((hO'o.prod isOpen_univ).mem_nhds (hmem q hq).1)
    have e2 : ContDiffAt ℝ ∞ (fun y => Φ (κ.symm y)) (g (Φ q, 0)) := d1.contDiffAt (κ.open_target.mem_nhds (hmem q hq).2)
    have e3 : HasFDerivAt (fun p => Φ (κ.symm (g p))) _ (Φ q, 0) := (e2.differentiableAt (by simp)).hasFDerivAt.comp _ (e1.differentiableAt (by simp)).hasFDerivAt
    have e4 : HasDerivAt (fun t : ℝ => (Φ q, t • tanMap E Φ q v)) (0, tanMap E Φ q v) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (Φ q)).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const (tanMap E Φ q v))
    have e5 : fderiv ℝ g (Φ q, 0) (0, tanMap E Φ q v) = chartD (F := F) E κ q v := by
      have f1 : HasDerivAt (fun t : ℝ => g (Φ q, t • tanMap E Φ q v)) (fderiv ℝ g (Φ q, 0) (0, tanMap E Φ q v)) 0 := by
        refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := g) (f := fun t : ℝ => (Φ q, t • tanMap E Φ q v)) ?_ e4
        rw [zero_smul]; exact (e1.differentiableAt (by simp)).hasFDerivAt
      have f2 : HasDerivAt (fun t : ℝ => g (Φ q, t • tanMap E Φ q v)) (chartD (F := F) E κ q v) 0 := by
        have : (fun t : ℝ => g (Φ q, t • tanMap E Φ q v)) = fun t => κ q + t • chartD (F := F) E κ q v := funext fun t => by
          rw [← map_smul, hg0 q hq, map_smul]
        rw [this]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (chartD (F := F) E κ q v)).const_add (κ q)
      exact f1.unique f2
    rw [e3.fderiv, ContinuousLinearMap.comp_apply, e5, hg1 q hq]
    rw [hκ.fderiv_emb_symm hΦ (b3 hq), (hκ.chartD_symm (b3 hq)).2]
  · have h1 : g (Φ q, tanMap E Φ q v) ∈ κ.target := h.2
    rwa [hg0 q hq] at h1

/-! ## 3. The interpolation -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- An open set which contains `C × {0}`, `C` compact, contains `C × B_ρ(0)` for some `ρ > 0`. -/
theorem exists_radius {A V : Type*} [PseudoMetricSpace A] [NormedAddCommGroup V] {C : Set A} (hC : IsCompact C) {Ω : Set (A × V)} (hΩ : IsOpen Ω)
    (h : ∀ x ∈ C, (x, (0 : V)) ∈ Ω) : ∃ ρ > 0, ∀ x ∈ C, ∀ w : V, ‖w‖ < ρ → (x, w) ∈ Ω := by
  have h1 : C ×ˢ {(0 : V)} ⊆ Ω := by rintro ⟨x, w⟩ ⟨hx, hw⟩; obtain rfl : w = 0 := hw; exact h x hx
  obtain ⟨ρ, hρ, h2⟩ := (hC.prod isCompact_singleton).exists_thickening_subset_open hΩ h1
  refine ⟨ρ, hρ, fun x hx w hw => h2 (Metric.mem_thickening_iff.2 ⟨(x, 0), ⟨hx, rfl⟩, ?_⟩)⟩
  rw [Prod.dist_eq, dist_self, dist_zero_right]
  exact max_lt hρ hw

/-- **A smooth retraction near `Φ(Q)` and its derivative**, a projection onto the tangent spaces. -/
theorem exists_tanRetr (hΦ : IsProperEmbedding E Φ) : ∃ (ℛ : (ι → ℝ) → ι → ℝ) (O : Set (ι → ℝ)), ContDiff ℝ ∞ ℛ ∧ IsOpen O ∧ range Φ ⊆ O ∧ (∀ q, ℛ (Φ q) = Φ q) ∧
    (∀ z ∈ O, ℛ z ∈ range Φ) ∧ (∀ q, ∀ v : E, fderiv ℝ ℛ (Φ q) (tanMap E Φ q v) = tanMap E Φ q v) ∧ ∀ q w, ∃ v : E, fderiv ℝ ℛ (Φ q) w = tanMap E Φ q v := by
  obtain ⟨ℛ, O, h1, h2, h3, h4, h5⟩ := exists_contDiff_retraction hΦ
  have hd : ∀ q, HasFDerivAt ℛ (fderiv ℝ ℛ (Φ q)) (Φ q) := fun q => (h1.differentiable (by simp) _).hasFDerivAt
  refine ⟨ℛ, O, h1, h2, h3, h4, h5, fun q v => ?_, fun q w => ?_⟩
  · have e1 := (hd q).hasMFDerivAt.comp q (hasMFDerivAt_emb hΦ q)
    rw [show ℛ ∘ Φ = Φ from funext h4] at e1
    exact congrArg (fun L : E →L[ℝ] (ι → ℝ) => L v) (hasMFDerivAt_unique e1 (hasMFDerivAt_emb hΦ q))
  · have : Nonempty Q := ⟨q⟩
    obtain ⟨O', π, hO', a1, a2, a3⟩ := exists_open_retraction hΦ
    have b1 : HasMFDerivAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) π (ℛ (Φ q)) (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) π (ℛ (Φ q))) := by
      rw [h4]; exact ((a3.contMDiffAt (hO'.mem_nhds (a1 q))).mdifferentiableAt (by simp)).hasMFDerivAt
    have b2 := (hasMFDerivAt_emb hΦ (π (ℛ (Φ q)))).comp (Φ q) (b1.comp (Φ q) (hd q).hasMFDerivAt)
    have b3 : Φ ∘ π ∘ ℛ =ᶠ[𝓝 (Φ q)] ℛ := by
      filter_upwards [h2.mem_nhds (h3 (mem_range_self q))] with z hz
      obtain ⟨q', hq'⟩ := h5 z hz
      change Φ (π (ℛ z)) = ℛ z
      rw [← hq', a2]
    have b4 := hasMFDerivAt_unique (b2.congr_of_eventuallyEq b3.symm) (hd q).hasMFDerivAt
    have b5 : π (ℛ (Φ q)) = q := by rw [h4, a2]
    have b6 : ∀ q', q' = q → ∀ v : E, ∃ v' : E, tanMap E Φ q' v = tanMap E Φ q v' := fun q' h v => ⟨v, by rw [h]⟩
    obtain ⟨v', hv'⟩ := b6 _ b5 ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) π (ℛ (Φ q)) : (ι → ℝ) →L[ℝ] E) (fderiv ℝ ℛ (Φ q) w))
    exact ⟨v', (congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℝ) => L w) b4).symm.trans hv'⟩

variable {I : Type} [Fintype I]

variable (E Φ I) in
/-- **A smooth map `e(c, z, w)`**, `c ∈ ℝ^I`, with values in `Φ(Q)` near the points `(c, Φ q, 0)`, `e(c, Φ q, 0) = Φ q`, and with the derivative `id` in the tangent directions. -/
structure FibreAdd where
  e : (I → ℝ) × (ι → ℝ) × (ι → ℝ) → ι → ℝ
  smooth : ContDiff ℝ ∞ e
  zero : ∀ c q, e (c, Φ q, 0) = Φ q
  near : ∀ c q, ∀ᶠ p in 𝓝 (c, Φ q, 0), e p ∈ range Φ
  deriv : ∀ c q, ∀ v : E, fderiv ℝ e (c, Φ q, 0) (0, 0, tanMap E Φ q v) = tanMap E Φ q v

/-- **Interpolation**: for given maps `G_i` near compact sets `K_i` there is a map `e` which is `G_i` for `c = e_i`. -/
theorem exists_fibreAdd [DecidableEq I] (hΦ : IsProperEmbedding E Φ) {U : I → Set Q} (hU : ∀ i, IsOpen (U i)) (A : ∀ i, LocAdd E Φ (U i)) {K : I → Set Q}
    (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i) :
    ∃ F : FibreAdd E Φ I, ∀ i, ∃ ρ > 0, ∀ q ∈ K i, ∀ v : E, ‖tanMap E Φ q v‖ < ρ →
      (Φ q, tanMap E Φ q v) ∈ (A i).dom ∧ F.e (Pi.single i 1, Φ q, tanMap E Φ q v) = (A i).G (Φ q, tanMap E Φ q v) := by
  obtain ⟨ℛ, O, h1, h2, h3, h4, h5, h6, -⟩ := exists_tanRetr hΦ
  -- the domains, over `U i` only
  have hV : ∀ i, ∃ V : Set (ι → ℝ), IsOpen V ∧ Φ ⁻¹' V = U i := fun i => hΦ.isClosedEmbedding.isInducing.isOpen_iff.1 (hU i)
  choose V hVo hVU using hV
  have hD : ∀ i, IsOpen ((A i).dom ∩ V i ×ˢ univ) := fun i => (A i).isOpen.inter ((hVo i).prod isOpen_univ)
  have hUV : ∀ i q, Φ q ∈ V i ↔ q ∈ U i := fun i q => by rw [← hVU i]; rfl
  have hC : ∀ i, IsClosed ((fun q => (Φ q, (0 : ι → ℝ))) '' K i) := fun i => ((hK i).image (hΦ.contMDiff.continuous.prodMk continuous_const)).isClosed
  have hCD : ∀ i, (fun q => (Φ q, (0 : ι → ℝ))) '' K i ⊆ (A i).dom ∩ V i ×ˢ univ := fun i => by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(A i).mem q (hKU i hq), (hUV i q).2 (hKU i hq), mem_univ _⟩
  choose θ B b1 b2 b3 b4 b5 b6 _ using fun i => exists_contDiff_cutoff (hC i) (hD i) (hCD i)
  let G : I → (ι → ℝ) × (ι → ℝ) → ι → ℝ := fun i p => θ i p • ((A i).G p - (p.1 + p.2))
  have hG : ∀ i, ContDiff ℝ ∞ (G i) := fun i =>
    contDiff_cutoff_smul (b1 i) (hD i) (b6 i) (((A i).smooth.mono inter_subset_left).sub (contDiff_fst.add contDiff_snd).contDiffOn)
  -- the points `(Φ q, 0)`
  have hG0 : ∀ i q, G i (Φ q, 0) = 0 ∧ ∀ v : E, fderiv ℝ (G i) (Φ q, 0) (0, tanMap E Φ q v) = 0 := fun i q => by
    by_cases hq : q ∈ U i
    · have e0 : (A i).G (Φ q, 0) - (Φ q + 0) = 0 := by rw [(A i).zero q hq, add_zero, sub_self]
      refine ⟨by change θ i _ • ((A i).G (Φ q, 0) - (Φ q + 0)) = 0; rw [e0, smul_zero], fun v => ?_⟩
      have e1 : HasFDerivAt (A i).G (fderiv ℝ (A i).G (Φ q, 0)) (Φ q, 0) :=
        (((A i).smooth.contDiffAt ((A i).isOpen.mem_nhds ((A i).mem q hq))).differentiableAt (by simp)).hasFDerivAt
      have e2 : HasFDerivAt (θ i) (fderiv ℝ (θ i) (Φ q, 0)) (Φ q, 0) := ((b1 i).differentiable (by simp) _).hasFDerivAt
      have e3 : HasFDerivAt (fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2) (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ) + ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)) (Φ q, 0) :=
        hasFDerivAt_fst.add hasFDerivAt_snd
      have e4 : HasFDerivAt (G i) _ (Φ q, 0) := e2.smul (e1.sub e3)
      rw [e4.fderiv]
      simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', zero_add, (A i).deriv q hq, sub_self, smul_zero, add_zero, (A i).zero q hq]
    · have e1 : (Φ q, (0 : ι → ℝ)) ∉ tsupport (θ i) := fun h => hq ((hUV i q).1 (b6 i h).2.1)
      have e2 : G i =ᶠ[𝓝 (Φ q, 0)] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds e1] with p hp
        change θ i p • _ = 0
        rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
      exact ⟨e2.self_of_nhds, fun v => by rw [e2.fderiv_eq]; simp⟩
  let s : (I → ℝ) × (ι → ℝ) × (ι → ℝ) → ι → ℝ := fun p => p.2.1 + p.2.2 + ∑ i, p.1 i • G i p.2
  have hs : ContDiff ℝ ∞ s := ((contDiff_fst.comp contDiff_snd).add (contDiff_snd.comp contDiff_snd)).add
    (ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).comp contDiff_fst).smul ((hG i).comp contDiff_snd))
  have hs0 : ∀ c q, s (c, Φ q, 0) = Φ q := fun c q => by
    change Φ q + 0 + ∑ i, c i • G i (Φ q, 0) = Φ q
    simp [(hG0 _ q).1]
  refine ⟨⟨fun p => ℛ (s p), h1.comp hs, fun c q => by rw [hs0, h4], fun c q => ?_, fun c q v => ?_⟩, fun i => ?_⟩
  · have e1 : ∀ᶠ p in 𝓝 (c, Φ q, (0 : ι → ℝ)), s p ∈ O := hs.continuous.continuousAt.eventually_mem (h2.mem_nhds (by rw [hs0]; exact h3 (mem_range_self q)))
    exact e1.mono fun p hp => h5 _ hp
  · have e1 : HasFDerivAt ℛ (fderiv ℝ ℛ (Φ q)) (s (c, Φ q, 0)) := by rw [hs0]; exact (h1.differentiable (by simp) _).hasFDerivAt
    have e2 : HasFDerivAt s (fderiv ℝ s (c, Φ q, 0)) (c, Φ q, 0) := (hs.differentiable (by simp) _).hasFDerivAt
    have e3 : HasFDerivAt (fun p => ℛ (s p)) _ (c, Φ q, 0) := e1.comp _ e2
    rw [e3.fderiv, ContinuousLinearMap.comp_apply]
    suffices h : fderiv ℝ s (c, Φ q, 0) (0, 0, tanMap E Φ q v) = tanMap E Φ q v by rw [h, h6]
    have f1 : HasDerivAt (fun t : ℝ => ((c, Φ q, t • tanMap E Φ q v) : (I → ℝ) × (ι → ℝ) × (ι → ℝ))) (0, 0, tanMap E Φ q v) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) c).prodMk ((hasDerivAt_const (0 : ℝ) (Φ q)).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const (tanMap E Φ q v)))
    have f2 : HasDerivAt (fun t : ℝ => s (c, Φ q, t • tanMap E Φ q v)) (fderiv ℝ s (c, Φ q, 0) (0, 0, tanMap E Φ q v)) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := s) (f := fun t : ℝ => ((c, Φ q, t • tanMap E Φ q v) : (I → ℝ) × (ι → ℝ) × (ι → ℝ))) ?_ f1
      rw [zero_smul]; exact e2
    have f3 : HasDerivAt (fun t : ℝ => ((Φ q, t • tanMap E Φ q v) : (ι → ℝ) × (ι → ℝ))) (0, tanMap E Φ q v) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (Φ q)).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const (tanMap E Φ q v))
    have f4 : ∀ i, HasDerivAt (fun t : ℝ => c i • G i (Φ q, t • tanMap E Φ q v)) 0 0 := fun i => by
      have g1 : HasDerivAt (fun t : ℝ => G i (Φ q, t • tanMap E Φ q v)) (fderiv ℝ (G i) (Φ q, 0) (0, tanMap E Φ q v)) 0 := by
        refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := G i) (f := fun t : ℝ => ((Φ q, t • tanMap E Φ q v) : (ι → ℝ) × (ι → ℝ))) ?_ f3
        rw [zero_smul]; exact ((hG i).differentiable (by simp) _).hasFDerivAt
      rw [(hG0 i q).2 v] at g1
      have g2 : HasDerivAt (fun t : ℝ => c i • G i (Φ q, t • tanMap E Φ q v)) (c i • 0) 0 := g1.const_smul (c i)
      rwa [smul_zero] at g2
    have f5 : HasDerivAt (fun t : ℝ => s (c, Φ q, t • tanMap E Φ q v)) (tanMap E Φ q v) 0 := by
      have g1 : HasDerivAt (fun t : ℝ => Φ q + t • tanMap E Φ q v + ∑ i, c i • G i (Φ q, t • tanMap E Φ q v)) ((1 : ℝ) • tanMap E Φ q v + ∑ _i : I, 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (tanMap E Φ q v)).const_add (Φ q)).add (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => f4 i)
      rwa [one_smul, Finset.sum_const_zero, add_zero] at g1
    exact f2.unique f5
  · obtain ⟨ρ, hρ, h⟩ := exists_radius ((hK i).image hΦ.contMDiff.continuous) (b2 i) (by rintro _ ⟨q, hq, rfl⟩; exact b3 i ⟨q, hq, rfl⟩)
    refine ⟨ρ, hρ, fun q hq v hv => ?_⟩
    have e1 : (Φ q, tanMap E Φ q v) ∈ B i := h _ ⟨q, hq, rfl⟩ _ hv
    have e2 := (b4 i e1).1
    obtain ⟨q', hq'⟩ := (A i).range q (hKU i hq) v e2
    refine ⟨e2, ?_⟩
    have e3 : s (Pi.single i 1, Φ q, tanMap E Φ q v) = (A i).G (Φ q, tanMap E Φ q v) := by
      change Φ q + tanMap E Φ q v + ∑ j, (Pi.single i 1 : I → ℝ) j • G j (Φ q, tanMap E Φ q v) = _
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
      change Φ q + tanMap E Φ q v + θ i (Φ q, tanMap E Φ q v) • ((A i).G _ - (Φ q + tanMap E Φ q v)) = _
      rw [b5 i _ e1, one_smul, add_sub_cancel]
    change ℛ (s _) = _
    rw [e3, ← hq', h4]

namespace FibreAdd

variable (F : FibreAdd E Φ I) {C : Set (I → ℝ)} {K : Set Q}

/-- **The values are in `Φ(Q)` for small `w`**, uniformly on compact sets. -/
theorem exists_ball (hΦ : IsProperEmbedding E Φ) (hC : IsCompact C) (hK : IsCompact K) :
    ∃ ρ > 0, ∀ c ∈ C, ∀ q ∈ K, ∀ w, ‖w‖ < ρ → F.e (c, Φ q, w) ∈ range Φ := by
  let T : ((I → ℝ) × (ι → ℝ)) × (ι → ℝ) ≃ₜ (I → ℝ) × (ι → ℝ) × (ι → ℝ) := Homeomorph.prodAssoc _ _ _
  obtain ⟨ρ, hρ, h⟩ := exists_radius (hC.prod (hK.image hΦ.contMDiff.continuous)) (Ω := T ⁻¹' interior {p | F.e p ∈ range Φ}) (isOpen_interior.preimage T.continuous)
    (by rintro ⟨c, _⟩ ⟨-, q, -, rfl⟩; exact mem_interior_iff_mem_nhds.2 (F.near c q))
  exact ⟨ρ, hρ, fun c hc q hq w hw => interior_subset (s := {p | F.e p ∈ range Φ}) (h (c, Φ q) ⟨hc, q, hq, rfl⟩ w hw)⟩

end FibreAdd

/-! ## 4. The inverse -/

section Inverse

variable {A V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A smooth inverse near a compact set**, for a map `(x, w) ↦ (x, f(x, w))` with `∂_w f = id` on the set. -/
theorem exists_smooth_inverse {f : A × V → V} (hf : ContDiff ℝ ∞ f) {N : Set (A × V)} (hN : IsCompact N) (hi : InjOn (fun x => (x.1, f x)) N)
    (hd : ∀ x ∈ N, ∀ w, fderiv ℝ f x (0, w) = w) {T₀ : Set (A × V)} (hT₀ : IsOpen T₀) (hNT : N ⊆ T₀) :
    ∃ (T : Set (A × V)) (g : A × V → A × V), IsOpen T ∧ N ⊆ T ∧ T ⊆ T₀ ∧ IsOpen ((fun x => (x.1, f x)) '' T) ∧ ContDiffOn ℝ ∞ g ((fun x => (x.1, f x)) '' T) ∧
      InjOn (fun x => (x.1, f x)) T ∧ ∀ x ∈ T, g (x.1, f x) = x := by
  set Ψ : A × V → A × V := fun x => (x.1, f x) with hΨ
  have hΨs : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk hf
  have hΨ' : ∀ x, HasFDerivAt Ψ ((ContinuousLinearMap.fst ℝ A V).prod (fderiv ℝ f x)) x := fun x =>
    hasFDerivAt_fst.prodMk (hf.differentiable (by simp) x).hasFDerivAt
  -- the set of the points at which the derivative is invertible
  let R : Set (A × V) := {x | fderiv ℝ Ψ x ∈ range ((↑) : ((A × V) ≃L[ℝ] (A × V)) → ((A × V) →L[ℝ] (A × V)))}
  have hR : IsOpen R := ContinuousLinearEquiv.isOpen.preimage (hΨs.continuous_fderiv (by simp))
  have hNR : N ⊆ R := fun x hx => by
    have h1 : Injective ((ContinuousLinearMap.fst ℝ A V).prod (fderiv ℝ f x)) := by
      refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      have h2 : y.1 = 0 := congrArg Prod.fst hy
      have h3 : fderiv ℝ f x y = 0 := congrArg Prod.snd hy
      have h4 : y = (0, y.2) := Prod.ext h2 rfl
      rw [h4, hd x hx] at h3
      rw [h4, h3]; rfl
    refine ⟨(LinearEquiv.ofInjectiveEndo _ h1).toContinuousLinearEquiv, ?_⟩
    rw [(hΨ' x).fderiv]; rfl
  have hloc : ∀ x ∈ R, ∃ e : OpenPartialHomeomorph (A × V) (A × V), x ∈ e.source ∧ (e : A × V → A × V) = Ψ ∧ ContDiffAt ℝ ∞ e.symm (Ψ x) := fun x hx => by
    obtain ⟨L, hL⟩ := hx
    have h1 : HasFDerivAt Ψ (L : (A × V) →L[ℝ] (A × V)) x := by rw [hL]; exact (hΨs.differentiable (by simp) x).hasFDerivAt
    exact ⟨hΨs.contDiffAt.toOpenPartialHomeomorph Ψ h1 (by simp), hΨs.contDiffAt.mem_toOpenPartialHomeomorph_source h1 (by simp), rfl,
      hΨs.contDiffAt.to_localInverse h1 (by simp)⟩
  obtain ⟨T₁, h1, h2, h3⟩ := hi.exists_isOpen_superset hN (fun x _ => hΨs.continuous.continuousAt) fun x hx => by
    obtain ⟨e, e1, e2, -⟩ := hloc x (hNR hx)
    exact ⟨e.source, e.open_source.mem_nhds e1, by rw [← e2]; exact e.injOn⟩
  set T := T₁ ∩ (T₀ ∩ R)
  have hT : IsOpen T := h1.inter (hT₀.inter hR)
  have hTi : InjOn Ψ T := h3.mono inter_subset_left
  have hg : ∀ x ∈ T, invFunOn Ψ T (Ψ x) = x := fun x hx => hTi.leftInvOn_invFunOn hx
  -- near a point of the image
  have key : ∀ x ∈ T, ∃ g' : A × V → A × V, ContDiffAt ℝ ∞ g' (Ψ x) ∧ ∀ᶠ y in 𝓝 (Ψ x), g' y ∈ T ∧ Ψ (g' y) = y := fun x hx => by
    obtain ⟨e, e1, e2, e3⟩ := hloc x hx.2.2
    refine ⟨e.symm, e3, ?_⟩
    have e4 : Ψ x ∈ e.target := by rw [← e2]; exact e.map_source e1
    have e5 : e.symm (Ψ x) = x := by rw [← e2]; exact e.left_inv e1
    filter_upwards [e.open_target.mem_nhds e4, e3.continuousAt.eventually_mem (hT.mem_nhds (by rw [e5]; exact hx))] with y a1 a2
    exact ⟨a2, by rw [← e2]; exact e.right_inv a1⟩
  refine ⟨T, invFunOn Ψ T, hT, subset_inter h2 (subset_inter hNT hNR), fun x hx => hx.2.1, isOpen_iff_mem_nhds.2 ?_, ?_, hTi, hg⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g', -, h4⟩ := key x hx
    filter_upwards [h4] with y hy using ⟨g' y, hy.1, hy.2⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g', h4, h5⟩ := key x hx
    refine (h4.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [h5] with y hy
    rw [← hy.2, hg _ hy.1, hy.2]

end Inverse

namespace FibreAdd

variable (F : FibreAdd E Φ I) {C : Set (I → ℝ)} {K : Set Q}

/-- **The inverse of `w ↦ e(c, Φ q, w)`**, `w` tangent at `q`: a smooth map on an open set which contains the points `(c, Φ q, Φ q)`, `c ∈ C`, `q ∈ K`. -/
theorem exists_inverse (hΦ : IsProperEmbedding E Φ) (hC : IsCompact C) (hK : IsCompact K) :
    ∃ (Ω : Set ((I → ℝ) × (ι → ℝ) × (ι → ℝ))) (inv : (I → ℝ) × (ι → ℝ) × (ι → ℝ) → ι → ℝ), IsOpen Ω ∧ ContDiffOn ℝ ∞ inv Ω ∧ (∀ c ∈ C, ∀ q ∈ K, (c, Φ q, Φ q) ∈ Ω) ∧
      (∀ c q q', (c, Φ q, Φ q') ∈ Ω → ∃ v : E, inv (c, Φ q, Φ q') = tanMap E Φ q v ∧ F.e (c, Φ q, tanMap E Φ q v) = Φ q') ∧
      ∃ ρ > 0, ∀ c ∈ C, ∀ q ∈ K, ∀ v : E, ‖tanMap E Φ q v‖ < ρ →
        (c, Φ q, F.e (c, Φ q, tanMap E Φ q v)) ∈ Ω ∧ inv (c, Φ q, F.e (c, Φ q, tanMap E Φ q v)) = tanMap E Φ q v := by
  obtain ⟨ℛ, O, h1, -, -, h4, -, h6, h7⟩ := exists_tanRetr hΦ
  let P : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ) := fderiv ℝ ℛ
  have hP : ContDiff ℝ ∞ P := h1.fderiv_right (by simp)
  have hPP : ∀ q w, P (Φ q) (P (Φ q) w) = P (Φ q) w := fun q w => by
    obtain ⟨v, hv⟩ := h7 q w
    change fderiv ℝ ℛ (Φ q) (fderiv ℝ ℛ (Φ q) w) = fderiv ℝ ℛ (Φ q) w
    rw [hv, h6]
  -- `(z, m) ↦ (z, P(z) m)` is injective on `Φ(Q) × Φ(Q)` near the diagonal over `K`
  let f₁ : (ι → ℝ) × (ι → ℝ) → ι → ℝ := fun p => P p.1 p.2 + (p.2 - ℛ p.2)
  have hf₁ : ContDiff ℝ ∞ f₁ := ((hP.comp contDiff_fst).clm_apply contDiff_snd).add (contDiff_snd.sub (h1.comp contDiff_snd))
  obtain ⟨T₁, -, a1, a2, -, -, -, a6, -⟩ := exists_smooth_inverse hf₁ (N := (fun q => (Φ q, Φ q)) '' K) (hK.image (hΦ.contMDiff.continuous.prodMk hΦ.contMDiff.continuous))
    (by
      rintro _ ⟨q, -, rfl⟩ _ ⟨q', -, rfl⟩ h
      have : Φ q = Φ q' := congrArg Prod.fst h
      exact Prod.ext this this)
    (by
      rintro _ ⟨q, -, rfl⟩ w
      have e1 : HasDerivAt (fun t : ℝ => ((Φ q, Φ q + t • w) : (ι → ℝ) × (ι → ℝ))) (0, w) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (Φ q)).prodMk (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (Φ q))
      have e2 : HasDerivAt (fun t : ℝ => f₁ (Φ q, Φ q + t • w)) (fderiv ℝ f₁ (Φ q, Φ q) (0, w)) 0 := by
        refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := f₁) (f := fun t : ℝ => ((Φ q, Φ q + t • w) : (ι → ℝ) × (ι → ℝ))) ?_ e1
        rw [zero_smul, add_zero]; exact (hf₁.differentiable (by simp) _).hasFDerivAt
      have e3 : HasDerivAt (fun t : ℝ => Φ q + t • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (Φ q)
      have e4 : HasDerivAt (fun t : ℝ => ℛ (Φ q + t • w)) (P (Φ q) w) 0 := by
        refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := ℛ) (f := fun t : ℝ => Φ q + t • w) ?_ e3
        rw [zero_smul, add_zero]; exact (h1.differentiable (by simp) _).hasFDerivAt
      have e5 : HasDerivAt (fun t : ℝ => f₁ (Φ q, Φ q + t • w)) (P (Φ q) w + (w - P (Φ q) w)) 0 :=
        ((P (Φ q)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) e3).add (e3.sub e4)
      rw [e2.unique e5, add_sub_cancel]) isOpen_univ (subset_univ _)
  have hinj : ∀ q q₁ q₂, (Φ q, Φ q₁) ∈ T₁ → (Φ q, Φ q₂) ∈ T₁ → P (Φ q) (Φ q₁) = P (Φ q) (Φ q₂) → q₁ = q₂ := fun q q₁ q₂ b1 b2 b3 => by
    have : (Φ q, Φ q₁) = (Φ q, Φ q₂) := a6 b1 b2 (Prod.ext rfl (by change P (Φ q) (Φ q₁) + (Φ q₁ - ℛ (Φ q₁)) = P (Φ q) (Φ q₂) + (Φ q₂ - ℛ (Φ q₂)); rw [h4, h4, b3, sub_self, sub_self]))
    exact hΦ.injective (congrArg Prod.snd this)
  -- the map to be inverted
  let j : ((I → ℝ) × (ι → ℝ)) × (ι → ℝ) → (I → ℝ) × (ι → ℝ) × (ι → ℝ) := fun x => (x.1.1, x.1.2, P x.1.2 x.2)
  have hj : ContDiff ℝ ∞ j := (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk ((hP.comp (contDiff_snd.comp contDiff_fst)).clm_apply contDiff_snd))
  let f : ((I → ℝ) × (ι → ℝ)) × (ι → ℝ) → ι → ℝ := fun x => P x.1.2 (F.e (j x)) + (x.2 - P x.1.2 x.2)
  have hPx : ContDiff ℝ ∞ fun x : ((I → ℝ) × (ι → ℝ)) × (ι → ℝ) => P x.1.2 := hP.comp (contDiff_snd.comp contDiff_fst)
  have hf : ContDiff ℝ ∞ f := (hPx.clm_apply (F.smooth.comp hj)).add (contDiff_snd.sub (hPx.clm_apply contDiff_snd))
  have hj0 : ∀ c q, j ((c, Φ q), 0) = (c, Φ q, 0) := fun c q => by change (c, Φ q, P (Φ q) 0) = _; rw [map_zero]
  set N : Set (((I → ℝ) × (ι → ℝ)) × (ι → ℝ)) := (fun x : (I → ℝ) × Q => ((x.1, Φ x.2), 0)) '' (C ×ˢ K) with hN
  have hNc : IsCompact N := (hC.prod hK).image ((continuous_fst.prodMk (hΦ.contMDiff.continuous.comp continuous_snd)).prodMk continuous_const)
  set T₀ : Set (((I → ℝ) × (ι → ℝ)) × (ι → ℝ)) := {x | j x ∈ interior {p | F.e p ∈ range Φ}} ∩ {x | (x.1.2, F.e (j x)) ∈ T₁} with hT₀
  have hT₀o : IsOpen T₀ := (isOpen_interior.preimage hj.continuous).inter
    (a1.preimage ((continuous_snd.comp continuous_fst).prodMk (F.smooth.continuous.comp hj.continuous)))
  have hNT : N ⊆ T₀ := by
    rintro _ ⟨⟨c, q⟩, ⟨-, hq⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · change j ((c, Φ q), 0) ∈ interior {p | F.e p ∈ range Φ}; rw [hj0]; exact mem_interior_iff_mem_nhds.2 (F.near c q)
    · change (Φ q, F.e (j ((c, Φ q), 0))) ∈ T₁; rw [hj0, F.zero]; exact a2 ⟨q, hq, rfl⟩
  obtain ⟨T, g, b1, b2, b3, b4, b5, b6, b7⟩ := exists_smooth_inverse hf hNc
    (by
      rintro _ ⟨⟨c, q⟩, -, rfl⟩ _ ⟨⟨c', q'⟩, -, rfl⟩ h
      have : (c, Φ q) = (c', Φ q') := congrArg Prod.fst h
      change ((c, Φ q), (0 : ι → ℝ)) = ((c', Φ q'), 0); rw [this])
    (by
      rintro _ ⟨⟨c, q⟩, -, rfl⟩ w
      change fderiv ℝ f ((c, Φ q), 0) (0, w) = w
      have e1 : HasDerivAt (fun t : ℝ => (((c, Φ q), t • w) : ((I → ℝ) × (ι → ℝ)) × (ι → ℝ))) (0, w) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (c, Φ q)).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const w)
      have e2 : HasDerivAt (fun t : ℝ => f ((c, Φ q), t • w)) (fderiv ℝ f ((c, Φ q), 0) (0, w)) 0 := by
        refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := f) (f := fun t : ℝ => (((c, Φ q), t • w) : ((I → ℝ) × (ι → ℝ)) × (ι → ℝ))) ?_ e1
        rw [zero_smul]; exact (hf.differentiable (by simp) _).hasFDerivAt
      obtain ⟨v, hv⟩ := h7 q w
      have hv' : P (Φ q) w = tanMap E Φ q v := hv
      have e3 : HasDerivAt (fun t : ℝ => ((c, Φ q, t • tanMap E Φ q v) : (I → ℝ) × (ι → ℝ) × (ι → ℝ))) (0, 0, tanMap E Φ q v) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) c).prodMk ((hasDerivAt_const (0 : ℝ) (Φ q)).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const (tanMap E Φ q v)))
      have e4 : HasDerivAt (fun t : ℝ => F.e (c, Φ q, t • tanMap E Φ q v)) (tanMap E Φ q v) 0 := by
        have e0 : HasFDerivAt F.e (fderiv ℝ F.e (c, Φ q, 0)) (c, Φ q, (0 : ℝ) • tanMap E Φ q v) := by
          rw [zero_smul]; exact (F.smooth.differentiable (by simp) _).hasFDerivAt
        have e0' := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := F.e) (f := fun t : ℝ => ((c, Φ q, t • tanMap E Φ q v) : (I → ℝ) × (ι → ℝ) × (ι → ℝ))) e0 e3
        rw [F.deriv] at e0'
        exact e0'
      have e5 : HasDerivAt (fun t : ℝ => t • w) w 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have e6 : (fun t : ℝ => f ((c, Φ q), t • w)) = fun t => P (Φ q) (F.e (c, Φ q, t • tanMap E Φ q v)) + (t • w - P (Φ q) (t • w)) := funext fun t => by
        change P (Φ q) (F.e (c, Φ q, P (Φ q) (t • w))) + _ = _
        rw [map_smul, hv']
      have e7 : HasDerivAt (fun t : ℝ => f ((c, Φ q), t • w)) (P (Φ q) (tanMap E Φ q v) + (w - P (Φ q) w)) 0 := by
        rw [e6]
        exact ((P (Φ q)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) e4).add (e5.sub ((P (Φ q)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) e5))
      rw [e2.unique e7, ← hv', hPP, add_sub_cancel]) hT₀o hNT
  -- the inverse
  let k : (I → ℝ) × (ι → ℝ) × (ι → ℝ) → ((I → ℝ) × (ι → ℝ)) × (ι → ℝ) := fun p => ((p.1, p.2.1), P p.2.1 p.2.2)
  have hk : ContDiff ℝ ∞ k := (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk ((hP.comp (contDiff_fst.comp contDiff_snd)).clm_apply (contDiff_snd.comp contDiff_snd))
  have hball : ∀ c q, ∀ v : E, ((c, Φ q), tanMap E Φ q v) ∈ T → (c, Φ q, F.e (c, Φ q, tanMap E Φ q v)) ∈ k ⁻¹' ((fun x => (x.1, f x)) '' T) ∩ {p | (p.2.1, p.2.2) ∈ T₁} ∧
      (g (k (c, Φ q, F.e (c, Φ q, tanMap E Φ q v)))).2 = tanMap E Φ q v := fun c q v hT => by
    have e1 : P (Φ q) (tanMap E Φ q v) = tanMap E Φ q v := h6 q v
    have e2 : f ((c, Φ q), tanMap E Φ q v) = P (Φ q) (F.e (c, Φ q, tanMap E Φ q v)) := by
      change P (Φ q) (F.e (c, Φ q, P (Φ q) (tanMap E Φ q v))) + (tanMap E Φ q v - P (Φ q) (tanMap E Φ q v)) = _
      rw [e1, sub_self, add_zero]
    have e3 : k (c, Φ q, F.e (c, Φ q, tanMap E Φ q v)) = ((c, Φ q), f ((c, Φ q), tanMap E Φ q v)) := by rw [e2]
    refine ⟨⟨⟨_, hT, e3.symm⟩, ?_⟩, ?_⟩
    · have e4 : (Φ q, F.e (c, Φ q, P (Φ q) (tanMap E Φ q v))) ∈ T₁ := (b3 hT).2
      rwa [e1] at e4
    · rw [e3]; exact congrArg Prod.snd (b7 _ hT)
  refine ⟨k ⁻¹' ((fun x : ((I → ℝ) × (ι → ℝ)) × (ι → ℝ) => (x.1, f x)) '' T) ∩ {p | (p.2.1, p.2.2) ∈ T₁}, fun p => (g (k p)).2, (b4.preimage hk.continuous).inter
    (a1.preimage continuous_snd), contDiff_snd.comp_contDiffOn (b5.comp hk.contDiffOn fun p hp => hp.1), fun c hc q hq => ?_, fun c q q' h => ?_, ?_⟩
  · have := (hball c q 0 (by rw [map_zero]; exact b2 ⟨(c, q), ⟨hc, hq⟩, rfl⟩)).1
    rwa [map_zero, F.zero] at this
  · obtain ⟨⟨⟨⟨c₁, z₁⟩, w⟩, hx, hx'⟩, h'⟩ := h
    obtain ⟨rfl, rfl⟩ : c₁ = c ∧ z₁ = Φ q := by
      have := congrArg Prod.fst hx'
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have e1 : P (Φ q) (F.e (c₁, Φ q, P (Φ q) w)) + (w - P (Φ q) w) = P (Φ q) (Φ q') := congrArg Prod.snd hx'
    have e2 := congrArg (P (Φ q)) e1
    rw [map_add, map_sub, hPP, hPP, hPP, sub_self, add_zero] at e2
    have e3 : w = P (Φ q) w := by rw [e2, add_eq_left, sub_eq_zero] at e1; exact e1
    obtain ⟨v, hv⟩ := h7 q w
    have hv' : w = tanMap E Φ q v := e3.trans hv
    refine ⟨v, ?_, ?_⟩
    · have e4 : k (c₁, Φ q, Φ q') = ((c₁, Φ q), f ((c₁, Φ q), w)) := hx'.symm
      change (g (k (c₁, Φ q, Φ q'))).2 = _
      rw [e4]; exact (congrArg Prod.snd (b7 _ hx)).trans hv'
    · obtain ⟨c1, c2⟩ := b3 hx
      have c1' : F.e (c₁, Φ q, P (Φ q) w) ∈ range Φ := interior_subset (s := {p | F.e p ∈ range Φ}) c1
      have c2' : (Φ q, F.e (c₁, Φ q, P (Φ q) w)) ∈ T₁ := c2
      rw [← hv', e3]
      obtain ⟨q'', hq''⟩ := c1'
      rw [← hq''] at c2' e2 ⊢
      rw [hinj q q'' q' c2' h' e2]
  · obtain ⟨ρ, hρ, h⟩ := exists_radius (hC.prod (hK.image hΦ.contMDiff.continuous)) b1 (by rintro ⟨c, _⟩ ⟨hc, q, hq, rfl⟩; exact b2 ⟨(c, q), ⟨hc, hq⟩, rfl⟩)
    exact ⟨ρ, hρ, fun c hc q hq v hv => hball c q v (h _ ⟨hc, q, hq, rfl⟩ _ hv)⟩

end FibreAdd

end SFT.Filler
