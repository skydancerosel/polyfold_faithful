import GWMemoir.P1Int3

/-!
# The local sheet formula with the sign `+1`

HWZ, *Applications of Polyfold Theory I* (Mem. AMS 248, no. 1179), Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`; read through the 2021 book, Definition 6.6.16 (p. 225), Definition 9.3.5
(p. 426), (9.21) (p. 441), Theorem 9.5.4 (p. 438), Theorem 15.4.1 and Definition 15.4.2
(pp. 701–702).

`p1_locAt` and `p1_integral_rep` (`GWMemoir.P1Int1`, `GWMemoir.P1Int2`) give the local sheet
formula and the integral with a sign `±1`.  The sign is the sign of the frame of a graph chart
against the orientation of the sheets of the structure described by kernels.  Here it is `+1` when
that frame is positive at the centre.

## Structures described by kernels for `Λ₀` (generic)

* `p1k_isZeroAt`, `p1k_subOp_eq`, `p1k_isLinSurjAt`: on a sheet `Mᵢ` of a structure described by
  kernels for the trivial multisection, `f(y) = 0`, the operator `(f − sᵢ)'(y)` in a chart point
  whose chart lies in `O` is Part I's `f'(y)` (`linZero`), and `f'(y)` is onto.
* **`p1k_mem_frames_iff`**: a frame of `T_yMᵢ` is positive for the orientation of the sheet iff
  its chart vectors in any chart `c` at `y` with domain in `O` lie in `ker f'(y)` and their wedge
  spans the tangent orientation `tangentOr` of `o_y` read in `c`.
* `p1k_isPos_iff`: `IsPos` for the oriented tangent sets of the sheets, as frames.

## The sign `+1`

* `p1_sheetSum_eq_pos`: `p1_sheetSum_eq_unif` with `s = 1` when the frame of the graph chart is
  positive at `x` for every sheet.
* `p1_exists_structure_or`: `t4zl_exists_structure` with the orientations of the sheets of the
  restricted structure those of the structure described by kernels.
* **`p1_locAt_pos`**: `p1_locAt` with sign `s₀` when the frame of the graph chart at `obj y₀` is
  positive for the orientation of every sheet of `K` through `obj y₀`.
* `P1SmChartAtPos`: `P1SmChartAt` with this positivity.
* **`p1_locAt_rep_pos`**, **`p1_integral_rep_pos`**, **`p1_integral_of_obj_pos`**: the versions
  of `p1_locAt_rep`, `p1_integral_rep` and `p1_integral_of_obj` with the sign `+1`.
* `p1SmChartAtPos_witness`: the predicate `P1SmChartAtPos` is satisfiable.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open Polyfold.EpGroupoid MPolyfold StrongRetr

/-! ## 1. Structures described by kernels for `Λ₀` -/

section Kernel

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.Obj}

/-- On a sheet of a structure described by kernels for `Λ₀`, `f(y) = 0`. -/
theorem p1k_isZeroAt (K : KernelBranching A f (zeroMultisection A) x) {i : K.ι} {y : A.Obj}
    (hy : y ∈ K.M i) : IsZeroAt A.P f y :=
  (K.eq_of_mem hy).trans (kernelBranching_sAll_eq_fiberZero K _ (K.mem_O hy))

/-- **`(f − sᵢ)'(y)` is `f'(y)`** in a chart point whose chart lies in `O`: the local section
`sᵢ` is the zero section there. -/
theorem p1k_subOp_eq (hf : A.B.IsScFredholmSection f)
    (K : KernelBranching A f (zeroMultisection A) x) {i : K.ι} {y : A.Obj} (hy : y ∈ K.M i)
    (p : ChartPoint A.B y) (hsub : p.c.φ.source ⊆ K.O) :
    subOp hf.isScSmooth (K.isScPlus i) p hsub (K.eq_of_mem hy) =
      p.linZero hf (p1k_isZeroAt K hy) := by
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  rw [coe_subOp, ChartPoint.coe_linZero, linAt_apply]
  have hs0 : EqOn (fiberZero A.P) (K.s i) p.c.φ.source := fun z hz =>
    (kernelBranching_sAll_eq_fiberZero K _ (hsub hz)).symm
  rw [subDeriv_congr_sec p.isChart hf.isScSmooth (isScPlusSectionOn_fiberZero isOpen_univ)
    (subset_univ _) hs0 p.mem_U]
  unfold subDeriv
  refine congrArg (fun M : p.c.φ.model.E 0 →L[ℝ] p.c.F 0 => M v) ?_
  refine scDeriv_eq_of_eqOn_relOpen p.c.relOpen
    (isSc1_sub_comp_r hf.isScSmooth (isScPlusSectionOn_fiberZero isOpen_univ) p.isChart
      (subset_univ _))
    (hf.isScSmooth.isSc1_principal_comp_r p.isChart) subset_rfl subset_rfl (fun u hu => ?_)
    p.mem_U
  have hO := p.c.r_mem_O hu
  change p.c.principal f (r p.c.R u) - p.c.principal (fiberZero A.P) (r p.c.R u) =
    p.c.principal f (r p.c.R u)
  have h0 : p.c.principal (fiberZero A.P) (r p.c.R u) = 0 :=
    p.c.snd_fiberZero (p.c.φ.symm_mapsTo hO)
  rw [h0, sub_zero]

/-- **On a sheet of a structure described by kernels for `Λ₀`, `f'(y)` is onto.** -/
theorem p1k_isLinSurjAt (hf : A.B.IsScFredholmSection f)
    (K : KernelBranching A f (zeroMultisection A) x) {i : K.ι} {y : A.Obj} (hy : y ∈ K.M i) :
    A.B.IsLinSurjAt f y := by
  set p := K.pt (K.mem_O hy) (K.smooth i y hy) with hp
  refine ⟨p.c, p.isChart, p.mem_source, p.z, p.toBase_z, fun k hk => ?_⟩
  have hkK : k ∈ p.K := by
    refine (mem_rangeS_ρCLM_iff p.c.isRetraction p.mem_O p.mem_U).2 ?_
    rwa [p.toBase_z]
  obtain ⟨v, hv⟩ := K.surj hf hy ⟨k, hkK⟩
  rw [p1k_subOp_eq hf K hy p (K.chart_subset y)] at hv
  exact ⟨v, congrArg Subtype.val hv⟩

/-- **The positive frames of a sheet of a structure described by kernels for `Λ₀`, read in any
chart** (2021 Theorem 15.4.1, Definition 15.4.2, pp. 701–702): for `y ∈ Mᵢ` and a chart `c` at
`y` with domain in `O`, a frame `v` of `T_yMᵢ` is positive iff its chart vectors lie in
`ker f'(y)` and their wedge spans the tangent orientation of `o_y` read in `c` (`tangentOr`). -/
theorem p1k_mem_frames_iff (hf : A.B.IsScFredholmSection f) (hsec : A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy)
    (K : KernelBranching A f (zeroMultisection A) x) {i : K.ι} {y : A.Obj} (hy : y ∈ K.M i)
    {c : StrongBundleChart A.X.PObj A.P} (hc : A.B.IsChart c) (hyc : y ∈ c.φ.source)
    (hsub : c.φ.source ⊆ K.O)
    (hn : finrank ℝ (c.linKer f (chartPtOf c hc hyc (K.smooth i y hy)).z) = K.dim i)
    (v : Fin (K.dim i) → A.X.PObj.TangentSpace) :
    v ∈ K.frames hf hsec o i y ↔ (∀ j, v j ∈ A.X.PObj.submanifoldTangent (K.M i) y) ∧
      ∃ (hmem : ∀ j, chartVec c.isChart (v j) ∈ c.linKer f (chartPtOf c hc hyc (K.smooth i y hy)).z)
        (hne : wedge (fun j => (⟨chartVec c.isChart (v j), hmem j⟩ :
          c.linKer f (chartPtOf c hc hyc (K.smooth i y hy)).z)) hn.symm ≠ 0),
        (chartPtOf c hc hyc (K.smooth i y hy)).tangentOr hf (p1k_isZeroAt K hy)
            (p1k_isLinSurjAt hf K hy)
            (toChartOr hf (K.smooth i y hy) c hc hyc (o y (K.smooth i y hy))) =
          rayOfNeZero ℝ _ hne := by
  set p := chartPtOf c hc hyc (K.smooth i y hy) with hp
  have he := p1k_subOp_eq hf K hy p hsub
  have hsurj : Surjective (subOp hf.isScSmooth (K.isScPlus i) p hsub (K.eq_of_mem hy)) := by
    rw [he]; exact p.linZero_surjective hf _ (p1k_isLinSurjAt hf K hy)
  have hfin : finrank ℝ ↥((LinearMap.ker ((subOp hf.isScSmooth (K.isScPlus i) p hsub
      (K.eq_of_mem hy) : ↥p.T →L[ℝ] ↥p.K) : ↥p.T →ₗ[ℝ] ↥p.K)).map
      (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)) = K.dim i := by
    rw [he, p.map_ker_linZero]; exact hn
  rw [K.frames_eq_chart hf hsec o hy hc hyc hsub hsurj hfin]
  exact mem_kerFrames_iff hf K.isOpen_O (K.isScPlus i) p hsub (K.eq_of_mem hy) (K.smooth i y hy)
    hsec hsurj _ _ hfin he (p.linZero_mem_linSet hf _)
    (p.linZero_surjective hf _ (p1k_isLinSurjAt hf K hy)) (p.map_ker_linZero hf _) hn v

/-- **`IsPos` for the oriented tangent set of a sheet** is membership in its frames, after the
reindexing by `dim Mᵢ = n`. -/
theorem p1k_isPos_iff {Λ : A.W → ℚ≥0} (K : KernelBranching A f Λ x)
    (hf : A.B.IsScFredholmSection f) (hsec : A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy) {i : K.ι} {y : A.Obj} {n : ℕ}
    (hd : K.dim i = n) (α : Fin n → A.X.PObj.TangentSpace) :
    (K.orTangent hf hsec o i y).IsPos α ↔ (fun j => α (Fin.cast hd j)) ∈ K.frames hf hsec o i y :=
  ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨hd, hm⟩⟩

end Kernel

/-! ## 2. The sum of the sheet integrals with the sign `+1` -/

section Sheet

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {Θ : Obj → ℚ}

open scoped Classical in
/-- **The sum of the sheet integrals near `x` with the sign `+1`** ((9.21)): as
`p1_sheetSum_eq_unif`, when the frame of the graph chart at `x` is positive for every sheet. -/
theorem p1_sheetSum_eq_pos (F : X.FormEval n Ω) (hn : 0 < n) {x : Obj}
    (C : X.OrientedTameStructure n Θ x) {N : Set Obj} (hM : ∀ i, C.M i = N)
    (hS : ∀ i, C.M i ∈ F.sheets) (c : X.PObj.GraphChart n N) (hx : x ∈ N)
    (hagree : ∀ i j, ∀ y ∈ N, ((C.orient i).tangent y).IsPos (c.tvec y) ↔
      ((C.orient j).tangent y).IsPos (c.tvec y))
    (hσ : ∑ i, (C.σ i : ℝ) = 1) (hpos : ∀ i, ((C.orient i).tangent x).IsPos (c.tvec x)) :
    ∃ W : Set Obj, IsOpen W ∧ x ∈ W ∧
      ∀ w : Ω, ∀ A ⊆ N ∩ W, MeasurableSet (c.coord '' A) →
        C.sheetSum (F.sheetIntegration hn) w A =
          ∫ u in c.coord '' A, F.ev w (c.tvec (c.q u)) := by
  have hne : Nonempty C.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hσ
    exact zero_ne_one hσ
  obtain ⟨i₀⟩ := hne
  have hNs : X.PObj.IsSmoothSubmanifold N := hM i₀ ▸ (C.isSubmanifoldOfDim i₀).1
  obtain ⟨W, hW, hxW, s, -, hsW⟩ := t4zl_sign_local hn (hM i₀) hNs c (C.orient i₀) hx
  have hs1 : s = 1 := by
    rw [← hsW x ⟨hx, hxW⟩]
    unfold MPolyfold.GraphChart.frameSgn
    rw [if_pos (hpos i₀)]
  subst hs1
  refine ⟨W, hW, hxW, fun w A hA hAm => ?_⟩
  have hsi : ∀ i, ∀ y ∈ A, c.frameSgn (C.orient i).tangent y = 1 := fun i y hy => by
    rw [← hsW y (hA hy)]
    unfold MPolyfold.GraphChart.frameSgn
    by_cases h : ((C.orient i).tangent y).IsPos (c.tvec y)
    · rw [if_pos h, if_pos ((hagree i i₀ y (hA hy).1).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hagree i i₀ y (hA hy).1).2 h'))]
  unfold OrientedTameStructure.sheetSum
  rw [Finset.sum_congr rfl fun i _ => by
    rw [FormEval.sheetIntegration_integ, t4zl_integ_eq F (hM i) (hS i) c (C.orient i) w
      (fun y hy => (hA hy).1) hAm (hsi i)], ← Finset.sum_mul, hσ, one_mul, one_mul]

end Sheet

/-! ## 3. The restricted structure keeps the orientations of the sheets -/

section Structure

universe u

variable {A : SEP.{u}}

/-- **`t4zl_exists_structure` with the orientations of the sheets**: the restricted structure has
the properties of `t4zl_exists_structure`, and at a point of a sheet its tangent orientation is
the oriented tangent set of a sheet of `K` through the point. -/
theorem p1_exists_structure_or {f : A.Obj → A.W} {Λ : A.W → NNRat}
    (hΛ : Λ = zeroMultisection A) (hf : A.B.IsScFredholmSection f)
    (hsec : A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy) {x : A.Obj}
    (K : KernelBranching A f Λ x) (hc : K.FramesContinuous hf hsec o) {n : ℕ}
    (hn : ∀ i, K.dim i = n) {T : A.Obj → A.X.PObj.OrTangent →₀ ℚ}
    (hR : (K.toOrientedTame hc hn).Represents T) {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (F : A.X.FormEval n Ω) {Z : Set A.Obj} (hΘ : (fun z => (Λ (f z) : ℚ)) = Z.indicator 1)
    (hx : x ∈ Z) {W' : Set A.Obj} (hW' : IsOpen W') (hxW : x ∈ W') :
    ∃ C : A.X.OrientedTameStructure n (fun z => (Λ (f z) : ℚ)) x,
      (∀ i, C.M i ∈ F.sheets) ∧ C.Represents T ∧ C.U ⊆ W' ∧ C.U ⊆ K.U ∧
      (∀ i, C.M i = Z ∩ C.U) ∧ ∑ i, (C.σ i : ℝ) = 1 ∧
      (∀ i j y, y ∈ Z ∩ C.U → ∀ v : Fin n → A.X.PObj.TangentSpace,
        ((C.orient i).tangent y).IsPos v ↔ ((C.orient j).tangent y).IsPos v) ∧
      (∀ y ∈ Z ∩ C.U, ∃ j, y ∈ K.M j ∧
        A.X.PObj.submanifoldTangent (Z ∩ C.U) y = A.X.PObj.submanifoldTangent (K.M j) y) ∧
      ∀ i, ∀ y ∈ C.M i, ∃ j, y ∈ K.M j ∧ (C.orient i).tangent y = K.orTangent hf hsec o j y := by
  obtain ⟨C, hS, hCT, hCW, hCU, hsh⟩ := EpLocal.exists_restrict_mem_sheets_subset_sheet F
    (EpGroupoid.FormEval.tameOpen _) (K.toOrientedTame hc hn) hR hW' hxW
  obtain ⟨hM, hσ⟩ := EpLocal.M_eq_of_indicator hΘ C.toLocalBranchingStructure hx
  have hK : ∀ i, ∀ y ∈ C.M i, ∃ j, y ∈ K.M j ∧ C.M i = K.M j ∩ C.U ∧
      (C.orient i).tangent y = K.orTangent hf hsec o j y := by
    intro i y hy
    obtain ⟨j, hMj, htj⟩ := hsh i
    have ht : (C.orient i).tangent y = K.orTangent hf hsec o j y := by
      rw [htj y hy]
      exact KernelBranching.tangent_cast_aux (hn j) (K.orient hc j) y
    exact ⟨j, (hMj ▸ hy).1, hMj, ht⟩
  have htan : ∀ i, ∀ y ∈ C.M i, ∀ j, C.M i = K.M j ∩ C.U →
      A.X.PObj.submanifoldTangent (C.M i) y = A.X.PObj.submanifoldTangent (K.M j) y := by
    intro i y hy j hMj
    rw [hMj, MPolyfold.submanifoldTangent_inter_isOpen C.isOpen_U (C.subset_U i hy)]
  refine ⟨C, hS, hCT, hCW, hCU, hM, by exact_mod_cast hσ, fun i i' y hy v => ?_, fun y hy => ?_,
    fun i y hy => ?_⟩
  · have hyi : y ∈ C.M i := by rw [hM i]; exact hy
    have hyi' : y ∈ C.M i' := by rw [hM i']; exact hy
    obtain ⟨j, hyj, hMj, htj⟩ := hK i y hyi
    obtain ⟨j', hyj', hMj', htj'⟩ := hK i' y hyi'
    rw [htj, htj']
    refine t4zl_isPos_iff hΛ K hf hsec o hyj hyj' ?_ (hn j) (hn j') v
    rw [← htan i y hyi j hMj, ← htan i' y hyi' j' hMj', hM i, hM i']
  · have hyi : ∃ i : C.ι, True := by
      by_contra h
      have hemp : IsEmpty C.ι := ⟨fun i => h ⟨i, trivial⟩⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hσ
      exact zero_ne_one hσ
    obtain ⟨i, -⟩ := hyi
    have hyi : y ∈ C.M i := by rw [hM i]; exact hy
    obtain ⟨j, hyj, hMj, -⟩ := hK i y hyi
    exact ⟨j, hyj, by rw [← hM i]; exact htan i y hyi j hMj⟩
  · obtain ⟨j, hyj, -, htj⟩ := hK i y hy
    exact ⟨j, hyj, htj⟩

end Structure

/-! ## 4. The local sheet formula with the sign of the chart -/

section Local

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {m : ℕ} (P : OrientedRegularPerturbation A f m)
  {ι : Type*} (w : ι → A.baseEP.epFormsInfty (m + 1)) (ρ : ι → (Fin 3 → E2) → ℝ)

/-- **The local sheet formula at `Φ(y₀)` with the sign `s₀`** (Definition 9.3.5, (9.21),
Theorem 15.4.1): `p1_locAt`, when moreover the frame of the graph chart at `obj y₀` is positive
for the orientation of every sheet of `K` through `obj y₀`. -/
theorem p1_locAt_pos (Φ : (Fin 3 → E2) → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))
    (Ω : Set (Fin 3 → E2)) (y₀ : Fin 3 → E2)
    (hΛ : P.Λ = zeroMultisection A) (hf : A.B.IsScFredholmSection f)
    (hsec : A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy)
    (hcan : ∀ x ∈ EpGroupoid.supp (fun z => (P.Λ (f z) : ℚ)),
      ∃ (K : KernelBranching A f P.Λ x) (hc : K.FramesContinuous hf hsec o)
        (hn : ∀ i, K.dim i = m + 1), (K.toOrientedTame hc hn).Represents P.T)
    {Z : Set A.Obj} (hΘ : (fun z => (P.Λ (f z) : ℚ)) = Z.indicator 1)
    (obj : (Fin 3 → E2) → A.Obj) (hxZ : obj y₀ ∈ Z)
    (hiso : Nat.card (A.X.Isotropy (obj y₀)) = 1) {r : ℝ} (hr0 : 0 < r)
    (hΦ : ∀ p ∈ Metric.ball y₀ r, (Φ p).1 = A.X.π (obj p)) (hrΩ : Metric.ball y₀ r ⊆ Ω)
    {W₀ : Set A.Obj} (hW₀ : IsOpen W₀) (hxW₀ : obj y₀ ∈ W₀)
    (hNb : ∀ y ∈ Z ∩ W₀, ∃ p ∈ Metric.ball y₀ r, obj p = y)
    (hinj : ∀ p ∈ Metric.ball y₀ r, ∀ p' ∈ Metric.ball y₀ r,
      A.X.π (obj p) = A.X.π (obj p') → obj p = obj p')
    (s₀ : ℝ)
    (hchart : ∀ (K : KernelBranching A f P.Λ (obj y₀)) (U : Set A.Obj), IsOpen U →
      obj y₀ ∈ U → U ⊆ W₀ → U ⊆ K.U →
      (∀ y ∈ Z ∩ U, ∃ j, y ∈ K.M j ∧
        A.X.PObj.submanifoldTangent (Z ∩ U) y = A.X.PObj.submanifoldTangent (K.M j) y) →
      ∃ (c : A.X.PObj.GraphChart (m + 1) (Z ∩ U))
        (ψ : (Fin 3 → E2) ≃ₜ EuclideanSpace ℝ (Fin (m + 1))),
        MeasurePreserving ψ volume volume ∧
        (∀ p ∈ Metric.ball y₀ r, obj p ∈ U → c.coord (obj p) = ψ p) ∧
        (∀ k, ∀ p ∈ Metric.ball y₀ r, obj p ∈ U →
          (A.baseEP.epFormsInftyEval (m + 1)).ev (w k) (c.tvec (obj p)) = s₀ * ρ k p) ∧
        ∀ j, obj y₀ ∈ K.M j → (K.orTangent hf hsec o j (obj y₀)).IsPos (c.tvec (obj y₀))) :
    P1LocAt P w ρ s₀ Φ Ω y₀ := by
  classical
  have hsupp : EpGroupoid.supp (fun z => (P.Λ (f z) : ℚ)) = Z := by
    ext y
    change 0 < (fun z => (P.Λ (f z) : ℚ)) y ↔ _
    rw [hΘ]
    by_cases hy : y ∈ Z
    · rw [indicator_of_mem hy]; exact ⟨fun _ => hy, fun _ => zero_lt_one⟩
    · rw [indicator_of_notMem hy]; exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hy⟩
  have hsat : ∀ y y', y ∈ Z → A.X.π y' = A.X.π y → y' ∈ Z := by
    intro y y' hy hπ
    obtain ⟨φ, hφs, hφt⟩ := (A.X.π_eq_π_iff).1 hπ
    rw [← hsupp] at hy ⊢
    have hfun := P.isBranched.isFunctorial φ
    rw [hφs, hφt] at hfun
    have hy0 : (0 : ℚ) < (P.Λ (f y) : ℚ) := hy
    have hy1 : (0 : ℚ) < (P.Λ (f y') : ℚ) := by rw [hfun]; exact hy0
    exact hy1
  have hxs : obj y₀ ∈ EpGroupoid.supp (fun z => (P.Λ (f z) : ℚ)) := hsupp ▸ hxZ
  obtain ⟨K, hc, hn, hR⟩ := hcan _ hxs
  obtain ⟨C, hS, hCT, hCW, hCU, hM, hσ, hag, htan, hor⟩ := p1_exists_structure_or hΛ hf hsec o K
    hc hn hR (A.baseEP.epFormsInftyEval (m + 1)) hΘ hxZ hW₀ hxW₀
  obtain ⟨c, ψ, hψ, hcoord, hev, hpos⟩ := hchart K C.U C.isOpen_U C.mem_U hCW hCU htan
  have hposC : ∀ i, ((C.orient i).tangent (obj y₀)).IsPos (c.tvec (obj y₀)) := fun i => by
    have hyi : obj y₀ ∈ C.M i := by rw [hM i]; exact ⟨hxZ, C.mem_U⟩
    obtain ⟨j, hyj, htj⟩ := hor i _ hyi
    rw [htj]
    exact hpos j hyj
  obtain ⟨W, hW, hxW, hsum⟩ := p1_sheetSum_eq_pos (A.baseEP.epFormsInftyEval (m + 1))
    (Nat.succ_pos m) C hM hS c ⟨hxZ, C.mem_U⟩ (fun i j y hy => hag i j y hy _) hσ hposC
  have hpt : ∀ p ∈ Metric.ball y₀ r, ∀ y ∈ C.U, A.X.π y = (Φ p).1 → y = obj p := by
    intro p hp y hy hπ
    obtain ⟨y', hy', hπ'⟩ := (Φ p).2
    rw [hsupp] at hy'
    have hyZ : y ∈ Z := hsat y' y hy' (hπ.trans hπ'.symm)
    obtain ⟨p', hp', rfl⟩ := hNb y ⟨hyZ, hCW hy⟩
    exact hinj p' hp' p hp (hπ.trans (hΦ p hp))
  set O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))) :=
    Subtype.val ⁻¹' (A.X.π '' (W ∩ C.U)) with hOdef
  have hOo : IsOpen O :=
    (A.X.proposition_7_1_8 _ (hW.inter C.isOpen_U)).preimage continuous_subtype_val
  have hsub : ∀ A' ⊆ Metric.ball y₀ r, Φ '' A' ⊆ O → obj '' A' ⊆ (Z ∩ C.U) ∩ W := by
    rintro A' hA' hΦA _ ⟨p, hp, rfl⟩
    obtain ⟨y, hy, hπ⟩ := hΦA (mem_image_of_mem Φ hp)
    have hyp := hpt p (hA' hp) y hy.2 hπ
    obtain ⟨y', hy', hπ'⟩ := (Φ p).2
    rw [hsupp] at hy'
    rw [← hyp]
    exact ⟨⟨hsat y' y hy' (hπ.trans hπ'.symm), hy.2⟩, hy.1⟩
  refine ⟨r, hr0, hrΩ, O, hOo,
    ⟨obj y₀, ⟨hxW, C.mem_U⟩, (hΦ y₀ (Metric.mem_ball_self hr0)).symm⟩, ?_,
    obj y₀, C, hS, hCT, ?_, fun k A' hA' hA'm hΦA => ?_⟩
  · rintro t ⟨y, hy, hπ⟩
    obtain ⟨y', hy', hπ'⟩ := t.2
    rw [hsupp] at hy'
    have hyZ : y ∈ Z := hsat y' y hy' (hπ.trans hπ'.symm)
    obtain ⟨p, hp, rfl⟩ := hNb y ⟨hyZ, hCW hy.2⟩
    exact ⟨p, hp, Subtype.ext ((hΦ p hp).trans hπ)⟩
  · rintro _ ⟨t, ⟨y, hy, hπ⟩, rfl⟩
    exact ⟨y, hy.2, hπ⟩
  · have hAN := hsub A' hA' hΦA
    have hpre : ∀ i, A.X.π ⁻¹' (Subtype.val '' (Φ '' A')) ∩ C.M i = obj '' A' ∩ C.M i := by
      intro i
      ext y
      constructor
      · rintro ⟨⟨_, ⟨p, hp, rfl⟩, hπ⟩, hyM⟩
        refine ⟨⟨p, hp, ?_⟩, hyM⟩
        exact (hpt p (hA' hp) y (C.subset_U i hyM) hπ.symm).symm
      · rintro ⟨⟨p, hp, rfl⟩, hyM⟩
        exact ⟨⟨Φ p, mem_image_of_mem Φ hp, hΦ p (hA' hp)⟩, hyM⟩
    have him : c.coord '' (obj '' A') = ψ '' A' := by
      rw [image_image]
      exact image_congr fun p hp =>
        hcoord p (hA' hp) (hAN (mem_image_of_mem obj hp)).1.2
    have hI : ∫ p in A', (A.baseEP.epFormsInftyEval (m + 1)).ev (w k) (c.tvec (c.q (ψ p))) =
        s₀ * ∫ p in A', ρ k p := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hA'm fun p hp => ?_
      have hpN := hAN (mem_image_of_mem obj hp)
      change (A.baseEP.epFormsInftyEval (m + 1)).ev (w k) (c.tvec (c.q (ψ p))) = s₀ * ρ k p
      rw [← hcoord p (hA' hp) hpN.1.2, c.q_coord' hpN.1, hev k p (hA' hp) hpN.1.2]
    have h1 : C.sheetSum ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
        (Nat.succ_pos m)) (w k) (A.X.π ⁻¹' (Subtype.val '' (Φ '' A'))) =
        C.sheetSum ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration (Nat.succ_pos m)) (w k)
          (obj '' A') := C.sheetSum_congr _ (w k) hpre
    have h2 := hsum (w k) (obj '' A') hAN
      (by rw [him]; exact ψ.measurableEmbedding.measurableSet_image' hA'm)
    rw [him, hψ.setIntegral_image_emb ψ.measurableEmbedding, hI] at h2
    have h3 : C.localMeasure ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
        (Nat.succ_pos m)) (w k) (Subtype.val '' (Φ '' A')) =
        ((Nat.card (A.X.Isotropy (obj y₀)) : ℝ))⁻¹ *
          C.sheetSum ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration (Nat.succ_pos m)) (w k)
            (A.X.π ⁻¹' (Subtype.val '' (Φ '' A'))) := rfl
    rw [h3, hiso, Nat.cast_one, inv_one, one_mul, h1, h2]

end Local

/-! ## 5. The smooth chart with positive frames, and the integral `= mass` -/

section Rep

variable {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {pr : Y → Z}
  (S : StrongPolyfoldBundleStructure pr) {c : PolyfoldClass Z}
  (hS : (⟦S.toPolyfoldStructure⟧ : PolyfoldClass Z) = c)
  {f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
  (hf : S.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f)
  (hinv : ∀ φ : S.toPolyfoldStructure.X.Mor,
    f (S.toPolyfoldStructure.X.X.src φ) = f (S.toPolyfoldStructure.X.X.tgt φ))
  {Gm : Z → ULift.{1} (Fin 3 → S2)}
  (hGm : ∀ x, Gm (S.toPolyfoldStructure.β (S.toPolyfoldStructure.X.X.π x)) = f x)
  {fS : S.A.Obj → S.A.W}

/-- **The reading of the smooth chart at `obj y₀` with positive frames**: `P1SmChartAt`, and the
frame of the graph chart at `obj y₀` is positive for the orientation of every sheet through
`obj y₀` of the structure `K` described by kernels (the sheets oriented by `o`). -/
def P1SmChartAtPos (fS : S.A.Obj → S.A.W) (hfF : S.A.B.IsScFredholmSection fS)
    (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy) (Λ : S.A.W → ℚ≥0)
    (Z₀ : Set S.A.Obj) (obj : (Fin 3 → E2) → S.A.Obj) (y₀ : Fin 3 → E2) (r : ℝ)
    (W₀ : Set S.A.Obj) : Prop :=
  ∀ (K : KernelBranching S.A fS Λ (obj y₀)) (U : Set S.A.Obj), IsOpen U →
    obj y₀ ∈ U → U ⊆ W₀ → U ⊆ K.U →
    (∀ y ∈ Z₀ ∩ U, ∃ j, y ∈ K.M j ∧
      S.A.X.PObj.submanifoldTangent (Z₀ ∩ U) y = S.A.X.PObj.submanifoldTangent (K.M j) y) →
    ∃ c : S.A.X.PObj.GraphChart (5 + 1) (Z₀ ∩ U),
      (∀ p ∈ Metric.ball y₀ r, obj p ∈ U → c.coord (obj p) = p1Coord p) ∧
      (∀ p ∈ Metric.ball y₀ r, obj p ∈ U → ∀ j, ∀ y' : (powMPolyfold E2 S2 3).Level 1,
        (powMPolyfold E2 S2 3).levelVal 1 y' = f (obj p) →
        (MPolyfold.tangentChartMap (isChart_baseChart Homeomorph.ulift y')
          (MPolyfold.tangentMap hf (c.tvec (obj p) j))).2 =
          ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv ((f (obj p)).down i))
            (p1Basis j)) ∧
      ∀ j, obj y₀ ∈ K.M j → (K.orTangent hfF hsec o j (obj y₀)).IsPos (c.tvec (obj y₀))

/-- `P1SmChartAtPos` implies `P1SmChartAt`. -/
theorem P1SmChartAtPos.toChartAt {hfF : S.A.B.IsScFredholmSection fS}
    {hsec : S.A.B.HasScPlusSectionsThrough}
    {o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy} {Λ : S.A.W → ℚ≥0}
    {Z₀ : Set S.A.Obj} {obj : (Fin 3 → E2) → S.A.Obj} {y₀ : Fin 3 → E2} {r : ℝ}
    {W₀ : Set S.A.Obj} (h : P1SmChartAtPos S hf fS hfF hsec o Λ Z₀ obj y₀ r W₀) :
    P1SmChartAt S hf fS Λ Z₀ obj y₀ r W₀ := fun K U hU hxU hUW hUK htan => by
  obtain ⟨c, hcoord, hfr, -⟩ := h K U hU hxU hUW hUK htan
  exact ⟨c, hcoord, hfr⟩

/-- **The hypothesis `P1SmChartAtPos` is satisfiable**: it holds for `W₀ = ∅` (no open `U ∋ obj y₀`
lies in `W₀`). -/
theorem p1SmChartAtPos_witness (hfF : S.A.B.IsScFredholmSection fS)
    (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy) (Λ : S.A.W → ℚ≥0)
    (Z₀ : Set S.A.Obj) (obj : (Fin 3 → E2) → S.A.Obj) (y₀ : Fin 3 → E2) (r : ℝ) :
    P1SmChartAtPos S hf fS hfF hsec o Λ Z₀ obj y₀ r ∅ :=
  fun _ _ _ hxU hUW => absurd (hUW hxU) (notMem_empty _)

/-- **The local sheet formula with the sign `+1` at `Φ(y₀)` from the smooth chart**
(`p1_locAt_pos` with `s₀ = 1`; `p1_locAt_rep` with the frames positive at `obj y₀`). -/
theorem p1_locAt_rep_pos (P : OrientedRegularPerturbation S.A fS 5)
    (Φ : (Fin 3 → E2) → S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)))
    (Ω : Set (Fin 3 → E2)) (y₀ : Fin 3 → E2)
    (hΛ : P.Λ = zeroMultisection S.A) (hfF : S.A.B.IsScFredholmSection fS)
    (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy)
    (hcan : ∀ x ∈ EpGroupoid.supp (fun z => (P.Λ (fS z) : ℚ)),
      ∃ (K : KernelBranching S.A fS P.Λ x) (hc : K.FramesContinuous hfF hsec o)
        (hn : ∀ i, K.dim i = 5 + 1), (K.toOrientedTame hc hn).Represents P.T)
    {Z₀ : Set S.A.Obj} (hΘ : (fun z => (P.Λ (fS z) : ℚ)) = Z₀.indicator 1)
    (obj : (Fin 3 → E2) → S.A.Obj) (hxZ : obj y₀ ∈ Z₀)
    (hiso : Nat.card (S.A.X.Isotropy (obj y₀)) = 1) {r : ℝ} (hr0 : 0 < r)
    (hΦ : ∀ p ∈ Metric.ball y₀ r, (Φ p).1 = S.A.X.π (obj p)) (hrΩ : Metric.ball y₀ r ⊆ Ω)
    {W₀ : Set S.A.Obj} (hW₀ : IsOpen W₀) (hxW₀ : obj y₀ ∈ W₀)
    (hNb : ∀ y ∈ Z₀ ∩ W₀, ∃ p ∈ Metric.ball y₀ r, obj p = y)
    (hinj : ∀ p ∈ Metric.ball y₀ r, ∀ p' ∈ Metric.ball y₀ r,
      S.A.X.π (obj p) = S.A.X.π (obj p') → obj p = obj p')
    (hevp : ∀ p ∈ Metric.ball y₀ r, (f (obj p)).down = fun i => t4fChi.symm (p i))
    (hchart : P1SmChartAtPos S hf fS hfF hsec o P.Λ Z₀ obj y₀ r W₀) :
    P1LocAt P (p1W S hS hf hinv hGm) p1Rho 1 Φ Ω y₀ := by
  refine p1_locAt_pos P (p1W S hS hf hinv hGm) p1Rho Φ Ω y₀ hΛ hfF hsec o hcan hΘ obj hxZ hiso
    hr0 hΦ hrΩ hW₀ hxW₀ hNb hinj 1 fun K U hU hxU hUW hUK htan => ?_
  obtain ⟨c, hcoord, hfr, hpos⟩ := hchart K U hU hxU hUW hUK htan
  refine ⟨c, p1Coord.toHomeomorph, measurePreserving_p1Coord, hcoord, fun D' p hp hpU => ?_,
    hpos⟩
  have hyN : obj p ∈ Z₀ ∩ U := by
    obtain ⟨y', hy', hπ'⟩ := (Φ p).2
    refine ⟨?_, hpU⟩
    have hsupp : EpGroupoid.supp (fun z => (P.Λ (fS z) : ℚ)) = Z₀ := by
      ext y
      change 0 < (fun z => (P.Λ (fS z) : ℚ)) y ↔ _
      rw [hΘ]
      by_cases hy : y ∈ Z₀
      · rw [indicator_of_mem hy]; exact ⟨fun _ => hy, fun _ => zero_lt_one⟩
      · rw [indicator_of_notMem hy]
        exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hy⟩
    rw [hsupp] at hy'
    obtain ⟨φ, hφs, hφt⟩ := (S.A.X.π_eq_π_iff).1 (hπ'.trans (hΦ p hp))
    rw [← hsupp] at hy' ⊢
    have hfun := P.isBranched.isFunctorial φ
    rw [hφs, hφt] at hfun
    have hy0 : (0 : ℚ) < (P.Λ (fS y') : ℚ) := hy'
    change (0 : ℚ) < (P.Λ (fS (obj p)) : ℚ)
    rw [← hfun]; exact hy0
  have hχ : ∀ i, (f (obj p)).down i ∈ t4fChi.source := fun i => by
    rw [hevp p hp]; exact t4fChi_symm_mem_source _
  obtain ⟨jK, hyj, hTj⟩ := htan _ hyN
  have hαN : ∀ j, c.tvec (obj p) j ∈ S.A.X.PObj.submanifoldTangent (K.M jK) (obj p) :=
    fun j => by rw [← hTj]; exact c.tvec_mem hyN j
  rw [one_mul, p1_ev_frame S hS hf hinv hGm D' (K.isSubmanifoldOfDim jK).1 hyj hαN hχ
    (hfr p hp hpU), hevp p hp]
  congr 1
  funext i
  exact t4fChi.right_inv (by rw [t4fChi_target]; exact mem_univ _)

/-- **`∫_{(Θ, T̂)} ev^*τ_D = mass D`** (Theorem 9.5.4): `p1_integral_rep` with the local formula of
sign `+1` at every point of `Ω = p1Omega D`. -/
theorem p1_integral_rep_pos (P : OrientedRegularPerturbation S.A fS 5) (D : P1DiscData)
    (Φ : (Fin 3 → E2) → S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)))
    (hΦm : ∀ K, MeasurableSet[borel (S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)))] K →
      MeasurableSet (Φ ⁻¹' K))
    (hΦi : ∀ p ∈ p1Omega D, ∀ q ∈ p1Omega D, Φ p = Φ q → p = q)
    (hΦev : ∀ y ∈ p1Omega D, (Gm (S.γ (Φ y).1)).down = fun i => t4fChi.symm (y i))
    (hcov : ∀ s : S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)),
      (Gm (S.γ s.1)).down ∈ univ.pi D.disc → ∃ y ∈ p1Omega D, Φ y = s)
    (hpt : ∀ y₀ ∈ p1Omega D, P1LocAt P (p1W S hS hf hinv hGm) p1Rho 1 Φ (p1Omega D) y₀) :
    P.integral (p1W S hS hf hinv hGm D) = D.mass := by
  have hGc : Continuous fun s : S.A.X.OrbitSpace => (Gm (S.γ s)).down := by
    have h1 : Continuous Gm := by
      have := (ScMap.remark_16_1_9
        (toTrivialScMap S.toPolyfoldStructure (powMPolyfold E2 S2 3) hf hinv hGm hS)).1
      rwa [toFun_toTrivialScMap] at this
    exact continuous_uliftDown.comp (h1.comp S.γ.continuous)
  rw [← integral_p1Rho D, ← one_mul (∫ y, p1Rho D y)]
  refine p1_integral_eq P (p1W S hS hf hinv hGm) p1Rho Φ hΦm hΦi hpt D (integrable_p1Rho D)
    (fun y hy => p1Rho_eq_zero_of_not_mem D hy) (fun s => (Gm (S.γ s)).down) hGc
    D.isCompact_pi_disc.isClosed ?_ ?_ hcov
  · intro N hN y hy hγ α hα
    refine p1_ev_eq_zero S hS hf hinv hGm D hN hy ?_ hα
    have e := hGm y
    change (Gm (S.γ (S.A.X.π y))).down ∉ univ.pi D.disc at hγ
    change (Gm (S.γ (S.A.X.π y))) = f y at e
    rw [← e]; exact hγ
  · intro y hy
    have hyΩ : y ∈ p1Omega D := by
      by_contra h
      exact hy (p1Rho_eq_zero_of_not_mem D h)
    rw [hΦev y hyΩ]
    intro i _
    exact ⟨y i, p1Rho_ne_zero D hy i, rfl⟩

/-- **`∫_{(Λ₀ ∘ f, T̂)} ev^*τ_D = mass D` from a family of solutions over `Conf₃`**
(Theorem 9.5.4 through `p1_integral_rep_pos`): `p1_integral_of_obj` with the reading
`P1SmChartAtPos` of the sheet in the model, the frames of the graph charts positive at `obj y₀`
for the orientation of the sheets. -/
theorem p1_integral_of_obj_pos (P : OrientedRegularPerturbation S.A fS 5)
    (hΛ : P.Λ = zeroMultisection S.A) (hfF : S.A.B.IsScFredholmSection fS)
    (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy)
    (hcan : ∀ x ∈ EpGroupoid.supp (fun z => (P.Λ (fS z) : ℚ)),
      ∃ (K : KernelBranching S.A fS P.Λ x) (hc : K.FramesContinuous hfF hsec o)
        (hn : ∀ i, K.dim i = 5 + 1), (K.toOrientedTame hc hn).Represents P.T)
    {Z₀ : Set S.A.Obj} (hΘ : (fun z => (P.Λ (fS z) : ℚ)) = Z₀.indicator 1)
    (obj : (Fin 3 → E2) → S.A.Obj)
    (hZ : ∀ y, Injective y → obj y ∈ Z₀)
    (hiso : ∀ y, Injective y → Nat.card (S.A.X.Isotropy (obj y)) = 1)
    (hev : ∀ y, Injective y → (f (obj y)).down = fun i => t4fChi.symm (y i))
    (hc : ContinuousOn (fun y => S.A.X.π (obj y)) {y | Injective y})
    (hloc : ∀ y₀, Injective y₀ → ∀ ε > 0, ∃ r, 0 < r ∧ r ≤ ε ∧ ∃ W₀ : Set S.A.Obj,
      IsOpen W₀ ∧ obj y₀ ∈ W₀ ∧ (∀ y ∈ Z₀ ∩ W₀, ∃ p ∈ Metric.ball y₀ r, obj p = y) ∧
      P1SmChartAtPos S hf fS hfF hsec o P.Λ Z₀ obj y₀ r W₀)
    (hcov : ∀ x ∈ Z₀, Injective (f x).down → (∀ i, (f x).down i ∈ t4fChi.source) →
      ∃ y, Injective y ∧ S.A.X.π (obj y) = S.A.X.π x)
    (D : P1DiscData) :
    P.integral (p1W S hS hf hinv hGm D) = D.mass := by
  have hcΩ : ContinuousOn (fun y => S.A.X.π (obj y)) (p1Omega D) :=
    hc.mono fun y hy => p1Omega_injective D hy
  have hval : ∀ {y}, y ∈ p1Omega D → (p1Phi S hΘ obj hZ D y).1 = S.A.X.π (obj y) :=
    fun hy => p1Phi_val S hΘ obj hZ D hy
  -- `y ↦ |obj y|` is injective on the triples of distinct points
  have hinj : ∀ p q, Injective p → Injective q → S.A.X.π (obj p) = S.A.X.π (obj q) → p = q := by
    intro p q hp hq h
    have e := p1_f_eq_of_pi_eq S hGm h
    have e' := congrArg ULift.down e
    rw [hev p hp, hev q hq] at e'
    funext i
    exact t4fChi_symm_injective (congrFun e' i)
  refine p1_integral_rep_pos S hS hf hinv hGm P D (p1Phi S hΘ obj hZ D)
    (measurable_p1Phi S hΘ obj hZ D hcΩ) ?_ ?_ ?_ ?_
  · -- injectivity
    intro p hp q hq h
    have h' := congrArg Subtype.val h
    rw [hval hp, hval hq] at h'
    exact hinj p q (p1Omega_injective D hp) (p1Omega_injective D hq) h'
  · -- `ev ∘ Φ = χ̂⁻¹ ∘ y`
    intro y hy
    rw [hval hy]
    have e := hGm (obj y)
    change Gm (S.γ (S.A.X.π (obj y))) = f (obj y) at e
    rw [e, hev y (p1Omega_injective D hy)]
  · -- the covering
    rintro ⟨s, x, hx, rfl⟩ hs
    rw [p1_supp_eq S hΘ] at hx
    have e := hGm x
    change Gm (S.γ (S.A.X.π x)) = f x at e
    change (Gm (S.γ (S.A.X.π x))).down ∈ univ.pi D.disc at hs
    rw [e] at hs
    have hsrc : ∀ i, (f x).down i ∈ t4fChi.source := fun i => by
      obtain ⟨a, -, ha⟩ := hs i (mem_univ i)
      rw [← ha]; exact t4fChi_symm_mem_source a
    obtain ⟨y, hy, hyx⟩ := hcov x hx (p1_injective_of_mem_disc D hs) hsrc
    have hfy : (f (obj y)).down = (f x).down := congrArg ULift.down (p1_f_eq_of_pi_eq S hGm hyx)
    rw [hev y hy] at hfy
    have hyΩ : y ∈ p1Omega D :=
      pi_closedBall_subset_p1Omega D (p1_mem_closedBall_of_mem_disc D (hfy ▸ hs))
    exact ⟨y, hyΩ, Subtype.ext ((hval hyΩ).trans hyx)⟩
  · -- the local formula at the points of `Ω`
    intro y₀ hy₀
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 (isOpen_p1Omega D) y₀ hy₀
    obtain ⟨r, hr0, hrε, W₀, hW₀, hxW₀, hNb, hchart⟩ :=
      hloc y₀ (p1Omega_injective D hy₀) ε₀ hε₀
    have hrΩ : Metric.ball y₀ r ⊆ p1Omega D := (Metric.ball_subset_ball hrε).trans hball
    refine p1_locAt_rep_pos S hS hf hinv hGm P (p1Phi S hΘ obj hZ D) (p1Omega D) y₀ hΛ hfF hsec o
      hcan hΘ obj (hZ y₀ (p1Omega_injective D hy₀)) (hiso y₀ (p1Omega_injective D hy₀)) hr0
      (fun p hp => hval (hrΩ hp)) hrΩ hW₀ hxW₀ hNb ?_ (fun p hp => hev p
        (p1Omega_injective D (hrΩ hp))) hchart
    intro p hp p' hp' h
    rw [hinj p p' (p1Omega_injective D (hrΩ hp)) (p1Omega_injective D (hrΩ hp')) h]

end Rep

end GWMemoir
