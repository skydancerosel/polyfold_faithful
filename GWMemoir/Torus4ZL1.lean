import GWMemoir.Torus4ZJ1

/-!
# The local sheet formula with a sign from a graph chart: the generic part

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`; read through the 2021 book, Definition 9.3.5 (p. 426), (9.21) (p. 441),
the sheet integrals of §9.5, Theorem 15.4.1 and Definition 15.4.2 (pp. 701–702).  The statements
are for a strong ep-bundle model `A`, a section `f` and the trivial multisection `Λ₀`.

* `t4zl_isPos_iff`: in a structure described by kernels for `Λ₀`, two sheets through `y` with
  the same tangent space carry the same orientation at `y` (the local sections are the zero
  section, so the two operators `(f − sᵢ)'(y)` agree, and the orientation of the kernel is the
  one induced by `o_y`).
* `t4zl_exists_structure`: for `Θ = 1_Z`, inside every open neighbourhood of `x ∈ Z` there is an
  oriented tame structure describing `T̂`, with sheets `Z ∩ U` in the integration class, weights
  summing to `1`, and one orientation on all sheets.
* `t4zl_sheetSum_eq`: with a graph chart `c` of `Z ∩ U`, near `x` the sum of the sheet
  integrals of `A` is `s ∫_{c(A)} ω(frame of c)`, `s = ±1` (the sign of the frame against the
  orientation is locally constant, `exists_isOpen_isPos`, `exists_isOpen_not_isPos`).
* **`t4zl_locAt`**: the local sheet formula `T4zjLocAt σ` at `Φ(e₀, κ₀)`, `σ = ±1`, from a
  parametrization `p ↦ obj p` of the zeros near the point, trivial isotropy, and graph charts
  whose coordinates are a measure preserving `ψ : E × ℂ ≅ ℝ^{m+1}` and on whose frames `ω`
  takes the value `s₀ b(κ)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.SBLocalization Polyfold.EpGroupoid

universe u

/-! ## 1. One orientation on the sheets of a structure described by kernels for `Λ₀` -/

section Kernel

open StrongBundle StrongRetr MPolyfold

variable {A : SEP.{u}}

/-- The positive frames of a kernel, indexed by `Fin d` and by `Fin n` for `d = n`. -/
theorem t4zl_kerFrames_cast {f s : A.Obj → A.W} {O : Set A.Obj} {y : A.Obj}
    (hf : A.B.IsScFredholmSection f) (hO : IsOpen O) (hs : IsScPlusSectionOn A s O)
    (p : ChartPoint A.B y) (hsub : p.c.φ.source ⊆ O) (hfs : f y = s y)
    (hys : y ∈ A.X.PObj.smoothSet) (hsec : A.B.HasScPlusSectionsThrough)
    (hsurj : Surjective (subOp hf.isScSmooth hs p hsub hfs)) (o : p.Or f hf)
    (L : Set A.X.PObj.TangentSpace) {d n : ℕ} (h : d = n)
    (hn : finrank ℝ ↥((LinearMap.ker ((subOp hf.isScSmooth hs p hsub hfs : ↥p.T →L[ℝ] ↥p.K) :
      ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)) = d)
    (v : Fin n → A.X.PObj.TangentSpace) :
    (fun k => v (Fin.cast h k)) ∈ kerFrames hf hO hs p hsub hfs hys hsec hsurj o L hn ↔
      v ∈ kerFrames hf hO hs p hsub hfs hys hsec hsurj o L (hn.trans h) := by
  subst h
  rfl

/-- **The sheets of a structure described by kernels for `Λ₀` carry one orientation**
(Theorem 15.4.1, Definition 15.4.2): at a point `y` of two sheets `Mᵢ`, `Mⱼ` with the same
tangent space, a frame is positive for `o_{i,y}` iff it is positive for `o_{j,y}`. -/
theorem t4zl_isPos_iff {f : A.Obj → A.W} {Λ : A.W → NNRat} (hΛ : Λ = zeroMultisection A)
    {x : A.Obj} (K : KernelBranching A f Λ x) (hf : A.B.IsScFredholmSection f)
    (hsec : A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy) {i j : K.ι} {y : A.Obj}
    (hyi : y ∈ K.M i) (hyj : y ∈ K.M j)
    (hT : A.X.PObj.submanifoldTangent (K.M i) y = A.X.PObj.submanifoldTangent (K.M j) y)
    {n : ℕ} (hi : K.dim i = n) (hj : K.dim j = n) (v : Fin n → A.X.PObj.TangentSpace) :
    (K.orTangent hf hsec o i y).IsPos v ↔ (K.orTangent hf hsec o j y).IsPos v := by
  subst hΛ
  have hys := K.smooth i y hyi
  have hs0 : ∀ i' : K.ι, EqOn (fiberZero A.P) (K.s i') (K.pt (K.mem_O hyi) hys).c.φ.source :=
    fun i' z hz => (kernelBranching_sAll_eq_fiberZero K _ (K.chart_subset y hz)).symm
  have hop : subOp hf.isScSmooth (K.isScPlus i) (K.pt (K.mem_O hyi) hys) (K.chart_subset y)
      (K.eq_of_mem hyi) = subOp hf.isScSmooth (K.isScPlus j) (K.pt (K.mem_O hyi) hys)
        (K.chart_subset y) (K.eq_of_mem hyj) := by
    refine ContinuousLinearMap.ext fun w => Subtype.ext ?_
    change subDeriv (K.pt (K.mem_O hyi) hys).c f (K.s i) (K.pt (K.mem_O hyi) hys).z w.1 =
      subDeriv (K.pt (K.mem_O hyi) hys).c f (K.s j) (K.pt (K.mem_O hyi) hys).z w.1
    rw [subDeriv_congr_sec (K.pt (K.mem_O hyi) hys).isChart hf.isScSmooth
        (isScPlusSectionOn_fiberZero isOpen_univ) (subset_univ _) (hs0 i)
        (K.pt (K.mem_O hyi) hys).mem_U,
      subDeriv_congr_sec (K.pt (K.mem_O hyi) hys).isChart hf.isScSmooth
        (isScPlusSectionOn_fiberZero isOpen_univ) (subset_univ _) (hs0 j)
        (K.pt (K.mem_O hyi) hys).mem_U]
  have key : ∀ (i' : K.ι) (hy' : y ∈ K.M i') (h' : K.dim i' = n),
      (K.orTangent hf hsec o i' y).IsPos v ↔
        v ∈ kerFrames hf K.isOpen_O (K.isScPlus i') (K.pt (K.mem_O hyi) hys) (K.chart_subset y)
          (K.eq_of_mem hy') hys hsec (K.surj hf hy')
          (toChartOr hf hys (K.chart y) (K.isChart_chart y) (K.mem_chart (K.mem_O hyi))
            (o y hys))
          (A.X.PObj.submanifoldTangent (K.M i') y) ((K.finrank_ker hf hy').trans h') := by
    intro i' hy' h'
    constructor
    · rintro ⟨h, hm⟩
      change (fun k => v (Fin.cast h' k)) ∈ K.frames hf hsec o i' y at hm
      rw [K.frames_eq hf hsec o hy'] at hm
      exact (t4zl_kerFrames_cast hf K.isOpen_O (K.isScPlus i') _ (K.chart_subset y)
        (K.eq_of_mem hy') hys hsec (K.surj hf hy') _ _ h' (K.finrank_ker hf hy') v).1 hm
    · intro hm
      refine ⟨h', ?_⟩
      change (fun k => v (Fin.cast h' k)) ∈ K.frames hf hsec o i' y
      rw [K.frames_eq hf hsec o hy']
      exact (t4zl_kerFrames_cast hf K.isOpen_O (K.isScPlus i') _ (K.chart_subset y)
        (K.eq_of_mem hy') hys hsec (K.surj hf hy') _ _ h' (K.finrank_ker hf hy') v).2 hm
  rw [key i hyi hi, key j hyj hj, hT]
  exact iff_of_eq (congrArg (v ∈ ·) (kerFrames_eq_of_subOp_eq hf K.isOpen_O (K.isScPlus i)
    K.isOpen_O (K.isScPlus j) (K.pt (K.mem_O hyi) hys) (K.chart_subset y) (K.chart_subset y)
    (K.eq_of_mem hyi) (K.eq_of_mem hyj) hys hsec (K.surj hf hyi) (K.surj hf hyj) _ _ _ _ hop))

/-- **An oriented tame structure of `Θ = 1_Z` inside a given neighbourhood, with one orientation
on all sheets** (Definition 9.3.5, Theorem 15.4.1): the restriction of a structure described by
kernels for `Λ₀` which represents `T`. -/
theorem t4zl_exists_structure {f : A.Obj → A.W} {Λ : A.W → NNRat}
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
      ∀ y ∈ Z ∩ C.U, ∃ j, y ∈ K.M j ∧
        A.X.PObj.submanifoldTangent (Z ∩ C.U) y = A.X.PObj.submanifoldTangent (K.M j) y := by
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
  refine ⟨C, hS, hCT, hCW, hCU, hM, by exact_mod_cast hσ, fun i i' y hy v => ?_, fun y hy => ?_⟩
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

end Kernel

/-! ## 2. The sheet integrals in a graph chart, with a locally constant sign -/

section Sheet

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {Θ : Obj → ℚ}

/-- **The sign of the frame of a graph chart against an orientation is constant near a point**
(`exists_isOpen_isPos`, `exists_isOpen_not_isPos`). -/
theorem t4zl_sign_local (hn : 0 < n) {M N : Set Obj} (h : M = N)
    (hN : X.PObj.IsSmoothSubmanifold N) (c : X.PObj.GraphChart n N)
    (o : X.PObj.SubmanifoldOrientation M n) {x : Obj} (hx : x ∈ N) :
    ∃ W : Set Obj, IsOpen W ∧ x ∈ W ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ y ∈ N ∩ W, c.frameSgn o.tangent y = s := by
  classical
  subst h
  by_cases hp : c.tvec x ∈ o.frames x
  · obtain ⟨W, hW, hWe⟩ := c.exists_isOpen_isPos hN hn o
    have hxW : x ∈ M ∩ W := by rw [← hWe]; exact ⟨hx, hp⟩
    refine ⟨W, hW, hxW.2, 1, Or.inl rfl, fun y hy => ?_⟩
    have hy' : y ∈ {y | y ∈ M ∧ c.tvec y ∈ o.frames y} := by rw [hWe]; exact hy
    rw [c.frameSgn_tangent, if_pos hy'.2]
  · obtain ⟨W, hW, hWe⟩ := c.exists_isOpen_not_isPos hN hn o
    have hxW : x ∈ M ∩ W := by rw [← hWe]; exact ⟨hx, hp⟩
    refine ⟨W, hW, hxW.2, -1, Or.inr rfl, fun y hy => ?_⟩
    have hy' : y ∈ {y | y ∈ M ∧ c.tvec y ∉ o.frames y} := by rw [hWe]; exact hy
    rw [c.frameSgn_tangent, if_neg hy'.2]

/-- **The sheet integral in a graph chart where the sign of the frame is `s`**:
`∫_A ω|(N, o) = s ∫_{c(A)} ω(frame of c)`. -/
theorem t4zl_integ_eq (F : X.FormEval n Ω) {M N : Set Obj} (h : M = N) (hM : M ∈ F.sheets)
    (c : X.PObj.GraphChart n N) (o : X.PObj.SubmanifoldOrientation M n) (w : Ω) {A : Set Obj}
    (hA : A ⊆ N) (hAm : MeasurableSet (c.coord '' A)) {s : ℝ}
    (hs : ∀ y ∈ A, c.frameSgn o.tangent y = s) :
    F.integ w M o.tangent (A ∩ M) = s * ∫ u in c.coord '' A, F.ev w (c.tvec (c.q u)) := by
  subst h
  have hAM : A ∩ M = A := inter_eq_left.2 hA
  rw [hAM, FormEval.integ_eq hM o, ← F.chartInteg_congr hM.1 hM.1 c (FormEval.chart hM) o o w
    (fun y hy => ⟨hA hy, hA hy⟩) hAm.nullMeasurableSet (fun _ _ => rfl)]
  unfold FormEval.chartInteg
  rw [hAM, ← integral_const_mul]
  refine setIntegral_congr_fun hAm fun u hu => ?_
  obtain ⟨y, hy, rfl⟩ := hu
  change F.density c w o.tangent (c.q (c.coord y)) = s * F.ev w (c.tvec (c.q (c.coord y)))
  rw [c.q_coord' (hA hy)]
  unfold FormEval.density
  rw [hs y hy]

open scoped Classical in
/-- **The sum of the sheet integrals near `x`, in a graph chart of the common sheet** ((9.21),
2021 p. 441): if all sheets are `N`, carry one orientation and the weights sum to `1`, then
near `x` the sum is `s ∫_{c(A)} ω(frame of c)` with one sign `s = ±1`. -/
theorem t4zl_sheetSum_eq (F : X.FormEval n Ω) (hn : 0 < n) {x : Obj}
    (C : X.OrientedTameStructure n Θ x) {N : Set Obj} (hM : ∀ i, C.M i = N)
    (hS : ∀ i, C.M i ∈ F.sheets) (c : X.PObj.GraphChart n N) (hx : x ∈ N)
    (hagree : ∀ i j, ∀ y ∈ N, ((C.orient i).tangent y).IsPos (c.tvec y) ↔
      ((C.orient j).tangent y).IsPos (c.tvec y))
    (hσ : ∑ i, (C.σ i : ℝ) = 1) (w : Ω) :
    ∃ W : Set Obj, IsOpen W ∧ x ∈ W ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ A ⊆ N ∩ W, MeasurableSet (c.coord '' A) →
        C.sheetSum (F.sheetIntegration hn) w A =
          s * ∫ u in c.coord '' A, F.ev w (c.tvec (c.q u)) := by
  have hne : Nonempty C.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hσ
    exact zero_ne_one hσ
  obtain ⟨i₀⟩ := hne
  have hNs : X.PObj.IsSmoothSubmanifold N := hM i₀ ▸ (C.isSubmanifoldOfDim i₀).1
  obtain ⟨W, hW, hxW, s, hs, hsW⟩ := t4zl_sign_local hn (hM i₀) hNs c (C.orient i₀) hx
  refine ⟨W, hW, hxW, s, hs, fun A hA hAm => ?_⟩
  have hsi : ∀ i, ∀ y ∈ A, c.frameSgn (C.orient i).tangent y = s := fun i y hy => by
    rw [← hsW y (hA hy)]
    unfold MPolyfold.GraphChart.frameSgn
    by_cases h : ((C.orient i).tangent y).IsPos (c.tvec y)
    · rw [if_pos h, if_pos ((hagree i i₀ y (hA hy).1).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hagree i i₀ y (hA hy).1).2 h'))]
  unfold OrientedTameStructure.sheetSum
  rw [Finset.sum_congr rfl fun i _ => by
    rw [FormEval.sheetIntegration_integ, t4zl_integ_eq F (hM i) (hS i) c (C.orient i) w
      (fun y hy => (hA hy).1) hAm (hsi i)], ← Finset.sum_mul, hσ, one_mul]

end Sheet

/-! ## 3. The local sheet formula -/

section Local

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

variable {A : SEP.{u}} {f : A.Obj → A.W} {m : ℕ}

/-- **The local sheet formula at `Φ(e₀, κ₀)` with a sign `σ = ±1`** (Definition 9.3.5, (9.21),
Theorem 15.4.1), for the trivial multisection with a canonical orientation.  The zeros of `f`
near `x = obj (e₀, κ₀)` are the points `obj p`, `p ∈ B((e₀, κ₀), r)`; the isotropy of `x` is
trivial; and on every small open `U ∋ x` the sheet `Z ∩ U` has a graph chart whose coordinates
are a measure preserving `ψ` and on whose frames `ω = s₀ b(κ)`. -/
theorem t4zl_locAt (P : OrientedRegularPerturbation A f m) (w : A.baseEP.epFormsInfty (m + 1))
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (Φ : E × ℂ → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))) (e₀ : E) (κ₀ : ℂ)
    (hΛ : P.Λ = zeroMultisection A) (hf : A.B.IsScFredholmSection f)
    (hsec : A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy)
    (hcan : ∀ x ∈ EpGroupoid.supp (fun z => (P.Λ (f z) : ℚ)),
      ∃ (K : KernelBranching A f P.Λ x) (hc : K.FramesContinuous hf hsec o)
        (hn : ∀ i, K.dim i = m + 1), (K.toOrientedTame hc hn).Represents P.T)
    {Z : Set A.Obj} (hΘ : (fun z => (P.Λ (f z) : ℚ)) = Z.indicator 1)
    (obj : E × ℂ → A.Obj) (hΦ : ∀ p, (Φ p).1 = A.X.π (obj p)) (hxZ : obj (e₀, κ₀) ∈ Z)
    (hiso : Nat.card (A.X.Isotropy (obj (e₀, κ₀))) = 1) {r : ℝ} (hr0 : 0 < r)
    (hr2 : r ≤ 1 / 2) {W₀ : Set A.Obj} (hW₀ : IsOpen W₀) (hxW₀ : obj (e₀, κ₀) ∈ W₀)
    (hNb : ∀ y ∈ Z ∩ W₀, ∃ p ∈ Metric.ball (e₀, κ₀) r, obj p = y)
    (hinj : ∀ p ∈ Metric.ball (e₀, κ₀) r, ∀ p' ∈ Metric.ball (e₀, κ₀) r,
      A.X.π (obj p) = A.X.π (obj p') → obj p = obj p')
    (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hchart : ∀ (K : KernelBranching A f P.Λ (obj (e₀, κ₀))) (U : Set A.Obj), IsOpen U →
      obj (e₀, κ₀) ∈ U → U ⊆ W₀ → U ⊆ K.U →
      (∀ y ∈ Z ∩ U, ∃ j, y ∈ K.M j ∧
        A.X.PObj.submanifoldTangent (Z ∩ U) y = A.X.PObj.submanifoldTangent (K.M j) y) →
      ∃ (c : A.X.PObj.GraphChart (m + 1) (Z ∩ U))
        (ψ : E × ℂ ≃ₜ EuclideanSpace ℝ (Fin (m + 1))),
        MeasurePreserving ψ ((torusBasis hm₀).addHaar.prod volume) volume ∧
        (∀ p ∈ Metric.ball (e₀, κ₀) r, obj p ∈ U → c.coord (obj p) = ψ p) ∧
        ∀ p ∈ Metric.ball (e₀, κ₀) r, obj p ∈ U →
          (A.baseEP.epFormsInftyEval (m + 1)).ev w (c.tvec (obj p)) = s₀ * t4γBump p.2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ T4zjLocAt P w hm₀ σ Φ e₀ κ₀ := by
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
  have hxs : obj (e₀, κ₀) ∈ EpGroupoid.supp (fun z => (P.Λ (f z) : ℚ)) := hsupp ▸ hxZ
  obtain ⟨K, hc, hn, hR⟩ := hcan _ hxs
  obtain ⟨C, hS, hCT, hCW, hCU, hM, hσ, hag, htan⟩ := t4zl_exists_structure hΛ hf hsec o K hc
    hn hR (A.baseEP.epFormsInftyEval (m + 1)) hΘ hxZ hW₀ hxW₀
  obtain ⟨c, ψ, hψ, hcoord, hev⟩ := hchart K C.U C.isOpen_U C.mem_U hCW hCU htan
  obtain ⟨W, hW, hxW, s, hs, hsum⟩ := t4zl_sheetSum_eq (A.baseEP.epFormsInftyEval (m + 1))
    (Nat.succ_pos m) C hM hS c ⟨hxZ, C.mem_U⟩ (fun i j y hy => hag i j y hy _) hσ w
  -- the points of `Z` over the orbit of a point `obj p`
  have hpt : ∀ p ∈ Metric.ball (e₀, κ₀) r, ∀ y ∈ C.U, A.X.π y = (Φ p).1 → y = obj p := by
    intro p hp y hy hπ
    obtain ⟨y', hy', hπ'⟩ := (Φ p).2
    rw [hsupp] at hy'
    have hyZ : y ∈ Z := hsat y' y hy' (hπ.trans hπ'.symm)
    obtain ⟨p', hp', rfl⟩ := hNb y ⟨hyZ, hCW hy⟩
    exact hinj p' hp' p hp (hπ.trans (hΦ p))
  set O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))) :=
    Subtype.val ⁻¹' (A.X.π '' (W ∩ C.U)) with hOdef
  have hOo : IsOpen O :=
    (A.X.proposition_7_1_8 _ (hW.inter C.isOpen_U)).preimage continuous_subtype_val
  have hsub : ∀ A' ⊆ Metric.ball (e₀, κ₀) r, Φ '' A' ⊆ O → obj '' A' ⊆ (Z ∩ C.U) ∩ W := by
    rintro A' hA' hΦA _ ⟨p, hp, rfl⟩
    obtain ⟨y, hy, hπ⟩ := hΦA (mem_image_of_mem Φ hp)
    have hyp := hpt p (hA' hp) y hy.2 hπ
    obtain ⟨y', hy', hπ'⟩ := (Φ p).2
    rw [hsupp] at hy'
    rw [← hyp]
    exact ⟨⟨hsat y' y hy' (hπ.trans hπ'.symm), hy.2⟩, hy.1⟩
  refine ⟨s * s₀, ?_, r, hr0, hr2, O, hOo, ⟨obj (e₀, κ₀), ⟨hxW, C.mem_U⟩, (hΦ _).symm⟩, ?_,
    obj (e₀, κ₀), C, hS, hCT, ?_, fun A' hA' hA'm hΦA => ?_⟩
  · rcases hs with rfl | rfl <;> rcases hs₀ with rfl | rfl <;> norm_num
  · rintro t ⟨y, hy, hπ⟩
    obtain ⟨y', hy', hπ'⟩ := t.2
    rw [hsupp] at hy'
    have hyZ : y ∈ Z := hsat y' y hy' (hπ.trans hπ'.symm)
    obtain ⟨p, hp, rfl⟩ := hNb y ⟨hyZ, hCW hy.2⟩
    exact ⟨p, hp, Subtype.ext ((hΦ p).trans hπ)⟩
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
        exact ⟨⟨Φ p, mem_image_of_mem Φ hp, hΦ p⟩, hyM⟩
    have him : c.coord '' (obj '' A') = ψ '' A' := by
      rw [image_image]
      exact image_congr fun p hp =>
        hcoord p (hA' hp) (hAN (mem_image_of_mem obj hp)).1.2
    have hI : ∫ p in A', (A.baseEP.epFormsInftyEval (m + 1)).ev w (c.tvec (c.q (ψ p)))
        ∂((torusBasis hm₀).addHaar.prod volume) =
        s₀ * ∫ p in A', t4γBump p.2 ∂((torusBasis hm₀).addHaar.prod volume) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hA'm fun p hp => ?_
      have hpN := hAN (mem_image_of_mem obj hp)
      change (A.baseEP.epFormsInftyEval (m + 1)).ev w (c.tvec (c.q (ψ p))) = s₀ * t4γBump p.2
      rw [← hcoord p (hA' hp) hpN.1.2, c.q_coord' hpN.1, hev p (hA' hp) hpN.1.2]
    have h1 : C.sheetSum ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
        (Nat.succ_pos m)) w (A.X.π ⁻¹' (Subtype.val '' (Φ '' A'))) =
        C.sheetSum ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration (Nat.succ_pos m)) w
          (obj '' A') := C.sheetSum_congr _ w hpre
    have h2 := hsum (obj '' A') hAN
      (by rw [him]; exact ψ.measurableEmbedding.measurableSet_image' hA'm)
    rw [him, hψ.setIntegral_image_emb ψ.measurableEmbedding, hI, ← mul_assoc] at h2
    have h3 : C.localMeasure ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
        (Nat.succ_pos m)) w (Subtype.val '' (Φ '' A')) =
        ((Nat.card (A.X.Isotropy (obj (e₀, κ₀))) : ℝ))⁻¹ *
          C.sheetSum ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration (Nat.succ_pos m)) w
            (A.X.π ⁻¹' (Subtype.val '' (Φ '' A'))) := rfl
    rw [h3, hiso, Nat.cast_one, inv_one, one_mul, h1, h2]

end Local

end GWMemoir
