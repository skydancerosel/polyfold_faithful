import GWMemoir.P1SmUnif
import GWMemoir.P1Tau
import GWMemoir.Torus4ZL4

/-!
# The evaluation on the smooth chart of `Z_{0,3}(ℙ¹)` and the value of `ev^*τ` on its frame

HWZ, *Applications of Polyfold Theory I* (Mem. AMS 248, no. 1179), Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])` and `ev = (ev₁, ev₂, ev₃) : Z → (S²)³`; read through the 2021 book, §2.5 (the
tangent map), §4.4 (pull-back of forms) and Theorem 16.2.6.

* `p1ev_isScSmoothMap_of_contMDiff`: a `C^∞` map between finite-dimensional manifolds without
  boundary is sc-smooth between the M-polyfolds `manifoldMPolyfold`.
* `p1ev_contMDiff_pi`: a map into `Mᵐ` (product model) is `C^∞` when its components are.
* `contMDiff_p1Pt`, **`p1Conf_ev_isScSmoothMap`**: `Conf₃(S²) → (S²)³`, `p ↦ (p₁, p₂, p₃)`, is
  `C^∞`, hence sc-smooth.
* `p1SmEv`, **`p1SmEv_isScSmoothMap`**: on `O_sm = Conf₃(S²) × (H₀ ∩ B_r)`, the projection
  `(p, ξ) ↦ (p₁, p₂, p₃)` is sc-smooth; **`p1SmUnif_ev`**: it is `ev ∘ Ψ_sm`, the evaluation at the
  marked points of `Ψ_sm(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))` (`p1SmU_eval`).
* **`p1ev_evalFamily_frame`**: for an sc-smooth `f` into `(S²)³` and tangent vectors `α_j` over
  `y` whose images `Tf α_j` read `(Dχ̂³)⁻¹ B_j` in the charts of `(S²)³` at `f(y)`,
  `(f^*τ)(α) = β₁(χ̂ f(y)₁) β₂(χ̂ f(y)₂) β₃(χ̂ f(y)₃)` (`form_frame`).
* `p1ev_chartMap`, **`p1SmEv_tangentChartMap`**: in the product chart of `O_sm` at `(p, ξ)` (the
  chart `chartAt p` of `Conf₃(S²)` times the chart of the ball), a tangent vector with chart
  vector `(u, η)` is sent by `T(ev)` to the vector reading `(u₀, u₁, u₂)` in the chart of `(S²)³`
  at `p`; **`p1SmEv_evalFamily_frame`**: on the frame of `Conf₃ × {0}` given by the coordinates
  `χ̂³`, `ev^*τ` takes the value `β₁(χ̂ p₁) β₂(χ̂ p₂) β₃(χ̂ p₃)`.
* `p1Basis_addHaar_eq_volume`: the basis `p1Basis` of `(ℝ²)³` has Haar measure the volume;
  `p1Coord`, **`measurePreserving_p1Coord`**: the coordinates `(ℝ²)³ ≅ ℝ⁶` of `p1Basis` carry the
  volume to the volume.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace MeasureTheory

noncomputable section

namespace GWMemoir

open Polyfold MPolyfold

/-! ## 1. Smooth maps between manifolds are sc-smooth -/

section General

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M)
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F' H'} [I'.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] (h' : X' ≃ₜ M')

/-- **A `C^∞` map between finite-dimensional manifolds is sc-smooth** between the M-polyfolds
`manifoldMPolyfold` (constant sc-structures): in the charts `chartAt` the representative is the
`C^∞` map of Mathlib's `contMDiffOn_iff`. -/
theorem p1ev_isScSmoothMap_of_contMDiff {f : X → X'} (hf : ContMDiff I I' ∞ (h' ∘ f ∘ h.symm)) :
    (manifoldMPolyfold I M h).IsScSmoothMap (manifoldMPolyfold I' M' h') f := by
  set g := h' ∘ f ∘ h.symm with hg
  have hfeq : f = h'.symm ∘ g ∘ h := by
    funext x; simp [hg]
  have hfc : Continuous f := by
    rw [hfeq]; exact h'.symm.continuous.comp (hf.continuous.comp h.continuous)
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ hfc.continuousOn fun x _ => ?_
  have hgx : g (h x) = h' (f x) := by simp [hg]
  set e := chartAt H (h x)
  set e' := chartAt H' (g (h x))
  set φ := manifoldChart I h e
  set ψ := manifoldChart I' h' e'
  set V : Set X := h ⁻¹' e.source ∩ f ⁻¹' (h' ⁻¹' e'.source)
  have hVo : IsOpen V := (e.open_source.preimage h.continuous).inter
    ((e'.open_source.preimage h'.continuous).preimage hfc)
  have hVφ : V ⊆ φ.source := fun y hy => hy.1
  have hψ : (manifoldMPolyfold I' M' h').IsChart ψ :=
    isChart_manifoldChart h' (IsManifold.subset_maximalAtlas (chart_mem_atlas H' _))
  refine ⟨φ, ψ, V, isChart_manifoldChart_chartAt h x, hψ, hVo,
    ⟨mem_chart_source H (h x), by
      change h' (f x) ∈ e'.source
      rw [← hgx]; exact mem_chart_source H' _⟩,
    fun y hy => ⟨trivial, hy.1⟩, fun y hy => hy.2, ?_⟩
  obtain ⟨W, hW, hWeq⟩ := φ.exists_isOpen_image_eq hVφ hVo
  have hS : IsOpen (φ '' V) := by
    rw [hWeq]
    exact (e.isOpen_extend_target (I := I)).inter hW
  have hc := (contMDiffOn_iff.1 (hf.contMDiffOn (s := univ))).2 (h x) (g (h x))
  refine isScSmoothRetractMap_const_of_contDiffOn (V := F) (V' := F') hS ((hc.mono ?_).congr ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(extChartAt I (h x)).map_source (by rw [extChartAt_source]; exact hy.1), ?_⟩
    change (extChartAt I (h x)).symm (extChartAt I (h x) (h y)) ∈
      univ ∩ g ⁻¹' (extChartAt I' (g (h x))).source
    rw [(extChartAt I (h x)).left_inv (by rw [extChartAt_source]; exact hy.1),
      extChartAt_source]
    refine ⟨trivial, ?_⟩
    change h' (f (h.symm (h y))) ∈ e'.source
    rw [h.symm_apply_apply]; exact hy.2
  · rintro _ ⟨y, hy, rfl⟩
    rfl
  · rintro _ ⟨y, hy, rfl⟩
    change ψ (f (φ.symm (φ y))) ∈ ψ.model.O
    rw [φ.symm_apply_apply (hVφ hy)]
    exact ψ.mapsTo_model _ hy.2

end General

/-! ## 2. Maps into `Mᵐ` -/

section Pi

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}
  [IsManifold J ∞ N] [IsManifold I ∞ M]

/-- **A map into `Mᵐ` is `C^∞` when its components are**, for the product model
`ModelWithCorners.pi` (the extended charts of `Mᵐ` are the products of those of `M`). -/
theorem p1ev_contMDiff_pi {f : N → Fin m → M} (hf : ∀ i, ContMDiff J I ∞ fun x => f x i) :
    ContMDiff J (ModelWithCorners.pi fun _ : Fin m => I) ∞ f := by
  rw [contMDiff_iff]
  refine ⟨continuous_pi fun i => (hf i).continuous, fun x y => ?_⟩
  refine contDiffOn_pi' fun i => ?_
  have hi := (contMDiff_iff.1 (hf i)).2 x (y i)
  refine (hi.mono ?_).congr fun z _ => rfl
  rintro z ⟨hz1, hz2⟩
  refine ⟨hz1, ?_⟩
  have hz2' : f ((extChartAt J x).symm z) ∈ (chartAt (ModelPi fun _ : Fin m => H) y).source := by
    rw [← extChartAt_source (I := ModelWithCorners.pi fun _ : Fin m => I)]; exact hz2
  rw [piChartedSpace_chartAt] at hz2'
  change f ((extChartAt J x).symm z) i ∈ (extChartAt I (y i)).source
  rw [extChartAt_source]
  exact hz2' i (mem_univ i)

end Pi

/-! ## 3. The evaluation on `Conf₃(S²)` and on the smooth chart -/

/-- **`Conf₃(S²) → (S²)³`, `p ↦ (p₁, p₂, p₃)`, is `C^∞`.** -/
theorem contMDiff_p1Pt : ContMDiff p1I3 (powModel E2 3) ∞ p1Pt := by
  refine p1ev_contMDiff_pi fun i => ?_
  have hv : ContMDiff p1I3 (𝓘(ℝ, E2).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) ∞
      (Subtype.val : p1Conf3 → S2 × S2 × S2) := contMDiff_subtype_val
  fin_cases i
  · exact contMDiff_fst.comp hv
  · exact contMDiff_fst.comp (contMDiff_snd.comp hv)
  · exact contMDiff_snd.comp (contMDiff_snd.comp hv)

/-- **The evaluation `Conf₃(S²) → (S²)³` is sc-smooth.** -/
theorem p1Conf_ev_isScSmoothMap :
    p1ConfPoly.IsScSmoothMap (powMPolyfold E2 S2 3) fun p => ULift.up (p1Pt p) :=
  p1ev_isScSmoothMap_of_contMDiff (Homeomorph.refl _) Homeomorph.ulift contMDiff_p1Pt

section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The evaluation on `O_sm`**: `(p, ξ) ↦ (p₁, p₂, p₃)`. -/
def p1SmEv (r : ℝ) : p1SmO hA δ h0 hmono r → ULift.{1} (Fin 3 → S2) :=
  fun z => ULift.up (p1Pt z.1)

/-- **`ev` is sc-smooth on `O_sm`**: the projection to `Conf₃(S²)` followed by the evaluation. -/
theorem p1SmEv_isScSmoothMap {r : ℝ} (hr : 0 < r) :
    (p1SmPoly hA δ h0 hmono hr).IsScSmoothMap (powMPolyfold E2 S2 3) (p1SmEv hA δ h0 hmono r) := by
  have := p1SmO_paracompact hA δ h0 hmono hr
  exact p1Conf_ev_isScSmoothMap.comp (MPolyfold.isScSmoothMap_fst (P := p1ConfPoly)
    (Q := saUPolyR (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, Metric.mem_ball_self hr⟩))

/-- **`ev ∘ Ψ_sm` is the projection** `(p, ξ) ↦ (p₁, p₂, p₃)`: the stable map
`Ψ_sm(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))` takes the value `pᵢ` at the marked point `eᵢ`
(`p1SmU_eval`). -/
theorem p1SmUnif_ev {r : ℝ} (hr : 0 < r) (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ)
    (z : p1SmO hA δ h0 hmono r) :
    (ULift.up fun i => ((p1SmUnif hA δ h0 hmono hr hrR d).obj z).1.u
      (((p1SmUnif hA δ h0 hmono hr hrR d).obj z).1.dom.marked i) : ULift.{1} (Fin 3 → S2)) =
      p1SmEv hA δ h0 hmono r z := by
  rw [p1SmUnif_obj]
  exact congrArg ULift.up (funext fun i => p1SmU_eval hA δ h0 hmono z.1 z.2.down.1 i)

/-- **`ev ∘ Ψ_sm` is sc-smooth** on the uniformizer `p1SmUnif`. -/
theorem p1SmUnif_ev_isScSmoothMap {r : ℝ} (hr : 0 < r) (hrR : r ≤ p1SmRad hA δ h0 hmono)
    (d : ℝ) :
    (p1SmUnif hA δ h0 hmono hr hrR d).P.IsScSmoothMap (powMPolyfold E2 S2 3) fun z =>
      (ULift.up fun i => ((p1SmUnif hA δ h0 hmono hr hrR d).obj z).1.u
        (((p1SmUnif hA δ h0 hmono hr hrR d).obj z).1.dom.marked i) : ULift.{1} (Fin 3 → S2)) := by
  have e : (fun z => (ULift.up fun i => ((p1SmUnif hA δ h0 hmono hr hrR d).obj z).1.u
      (((p1SmUnif hA δ h0 hmono hr hrR d).obj z).1.dom.marked i) : ULift.{1} (Fin 3 → S2))) =
      p1SmEv hA δ h0 hmono r := funext (p1SmUnif_ev hA δ h0 hmono hr hrR d)
  rw [e]
  exact p1SmEv_isScSmoothMap hA δ h0 hmono hr

end Sm

/-! ## 4. `ev^*τ` on frames -/

/-- **`(f^*τ)(α) = β₁(χ̂ f(y)₁) β₂(χ̂ f(y)₂) β₃(χ̂ f(y)₃)`** for an sc-smooth `f` into `(S²)³` and
tangent vectors `α_j` over `y` whose images `Tf α_j` read `(Dχ̂³)⁻¹ B_j` in the charts of `(S²)³`
at `f(y) ∈ (dom χ̂)³` (`t4zl_evalFamily_pullback`, `form_frame`). -/
theorem p1ev_evalFamily_frame (D : P1DiscData) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ParacompactSpace Y] {P : MPolyfold Y} {f : Y → ULift.{1} (Fin 3 → S2)}
    (hf : P.IsScSmoothMap (powMPolyfold E2 S2 3) f) {y : Y} {α : Fin 6 → P.TangentSpace}
    (hαb : ∀ j, P.levelVal 1 (P.tangentProj (α j)) = y)
    (hχ : ∀ i, (f y).down i ∈ t4fChi.source)
    (hw : ∀ j, ∀ y' : (powMPolyfold E2 S2 3).Level 1,
      (powMPolyfold E2 S2 3).levelVal 1 y' = f y →
      (tangentChartMap (isChart_baseChart Homeomorph.ulift y') (tangentMap hf (α j))).2 =
        ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv ((f y).down i)) (p1Basis j)) :
    MPolyfold.evalFamily (MPolyfold.formPullback hf (formFamily Homeomorph.ulift D.form)) α =
      ∏ i, D.β i (t4fChi ((f y).down i)) := by
  rw [t4zl_evalFamily_pullback Homeomorph.ulift hf D.form (by norm_num) hαb hw]
  exact D.form_frame hχ

/-- `(u₀, u₁, u₂) ↦ ![u₀, u₁, u₂]`, `ℝ² × ℝ² × ℝ² → (ℝ²)³`. -/
def p1Tri : (E2 × E2 × E2) →L[ℝ] (Fin 3 → E2) :=
  ContinuousLinearMap.pi fun i => ![ContinuousLinearMap.fst ℝ E2 (E2 × E2),
    (ContinuousLinearMap.fst ℝ E2 E2).comp (ContinuousLinearMap.snd ℝ E2 (E2 × E2)),
    (ContinuousLinearMap.snd ℝ E2 E2).comp (ContinuousLinearMap.snd ℝ E2 (E2 × E2))] i

@[simp] lemma p1Tri_apply (u : E2 × E2 × E2) : p1Tri u = ![u.1, u.2.1, u.2.2] := by
  funext i
  fin_cases i <;> rfl

/-- **The coordinate frame of `χ̂³` read in the chart `chartAt p` of `Conf₃(S²)`**:
`y ↦ (Dχ̂(p₁)⁻¹ y₁, Dχ̂(p₂)⁻¹ y₂, Dχ̂(p₃)⁻¹ y₃)`. -/
def p1Lp (p : p1Conf3) : (Fin 3 → E2) →L[ℝ] (E2 × E2 × E2) :=
  ((P1DiscData.dchiInv (p1Pt p 0)).comp (ContinuousLinearMap.proj 0)).prod
    (((P1DiscData.dchiInv (p1Pt p 1)).comp (ContinuousLinearMap.proj 1)).prod
      ((P1DiscData.dchiInv (p1Pt p 2)).comp (ContinuousLinearMap.proj 2)))

lemma p1Tri_p1Lp (p : p1Conf3) (y : Fin 3 → E2) :
    p1Tri (p1Lp p y) = ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv (p1Pt p i)) y := by
  funext i
  fin_cases i <;> rfl

section SmFrame

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The product chart of `O_sm` at `(p, ξ)`**: the chart `chartAt p` of `Conf₃(S²)` times the
chart of the ball of `H₀`. -/
abbrev p1SmChart {r : ℝ} (hr : 0 < r) (p : p1Conf3) : MChart (p1SmO hA δ h0 hmono r) :=
  (manifoldChart p1I3 (Homeomorph.refl p1Conf3) (chartAt _ p)).prod
    (saURetractChart (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, Metric.mem_ball_self hr⟩)

theorem p1SmChart_isChart {r : ℝ} (hr : 0 < r) (p : p1Conf3) :
    (p1SmPoly hA δ h0 hmono hr).IsChart (p1SmChart hA δ h0 hmono hr p) := by
  have := p1SmO_paracompact hA δ h0 hmono hr
  exact (isChart_manifoldChart_chartAt (Homeomorph.refl p1Conf3) p).prod
    ((saUPolyR (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, Metric.mem_ball_self hr⟩).isChart_of_mem
      (mem_singleton _))

/-- **`ev` read in the product chart of `O_sm` at `p` and the chart of `(S²)³` at `p`** is the
linear map `(u, η) ↦ (u₀, u₁, u₂)`, on the whole model of the product chart. -/
theorem p1SmEv_chart {r : ℝ} (hr : 0 < r) (p : p1Conf3)
    (v : (p1SmChart hA δ h0 hmono hr p).model.E 0)
    (hv : v ∈ (p1SmChart hA δ h0 hmono hr p).model.O) :
    manifoldChart (powModel E2 3) Homeomorph.ulift.{1} (chartAt _ (p1Pt p))
      (p1SmEv hA δ h0 hmono r ((p1SmChart hA δ h0 hmono hr p).symm v)) = p1Tri v.1 := by
  set φ₁ := manifoldChart p1I3 (Homeomorph.refl p1Conf3) (chartAt _ p) with hφ₁
  have hv1 : v.1 ∈ φ₁.model.O := hv.1
  set q := φ₁.symm v.1 with hqdef
  have hq : φ₁ q = v.1 := φ₁.toPartialEquiv.right_inv (by rw [φ₁.target_eq]; exact hv1)
  change manifoldChart (powModel E2 3) Homeomorph.ulift.{1} (chartAt _ (p1Pt p))
    (ULift.up (p1Pt q)) =
    p1Tri v.1
  rw [← hq]
  funext i
  fin_cases i <;> rfl

/-- **The tangent map of `ev` on `O_sm`** (`t4zl_tangentChartMap_of_hasFDerivAt`): a tangent
vector at `(p, ξ)` with chart vector `(u, η)` in the product chart is sent to the vector reading
`(u₀, u₁, u₂)` in the chart of `(S²)³` at `p`. -/
theorem p1SmEv_tangentChartMap {r : ℝ} (hr : 0 < r) {z : p1SmO hA δ h0 hmono r}
    {α : (p1SmPoly hA δ h0 hmono hr).TangentSpace}
    (hαb : (p1SmPoly hA δ h0 hmono hr).levelVal 1
      ((p1SmPoly hA δ h0 hmono hr).tangentProj α) = z)
    (y' : (powMPolyfold E2 S2 3).Level 1)
    (hy' : (powMPolyfold E2 S2 3).levelVal 1 y' = p1SmEv hA δ h0 hmono r z) :
    (tangentChartMap (isChart_baseChart Homeomorph.ulift y')
      (tangentMap (p1SmEv_isScSmoothMap hA δ h0 hmono hr) α)).2 =
      p1Tri (MPolyfold.chartVec (p1SmChart_isChart hA δ h0 hmono hr z.1) α).1 := by
  have := p1SmO_paracompact hA δ h0 hmono hr
  set φ := p1SmChart hA δ h0 hmono hr z.1 with hφdef
  have hφ := p1SmChart_isChart hA δ h0 hmono hr z.1
  have hO : IsOpen φ.model.O :=
    (OpenPartialHomeomorph.isOpen_extend_target (I := p1I3) _).prod Metric.isOpen_ball
  have hrel : IsRelOpenInQuadrant φ.model.E φ.model.C φ.model.O := by
    refine ⟨(isPartialQuadrant_univ _).prod_univ _, φ.model.O, hO, ?_⟩
    ext v
    exact ⟨fun hv => ⟨hv, mem_univ _, mem_univ _⟩, fun hv => hv.1⟩
  have hx : z ∈ φ.source :=
    ⟨mem_manifoldChart_chartAt_source (I := p1I3) (Homeomorph.refl p1Conf3) z.1, mem_univ _⟩
  have hpt : Homeomorph.ulift ((powMPolyfold E2 S2 3).levelVal 1 y') = p1Pt z.1 := by
    rw [hy']; rfl
  have hfx : p1SmEv hA δ h0 hmono r z ∈ (baseChart Homeomorph.ulift y').source := by
    change Homeomorph.ulift (p1SmEv hA δ h0 hmono r z) ∈
      (chartAt (ModelPi fun _ : Fin 3 => E2)
        (Homeomorph.ulift ((powMPolyfold E2 S2 3).levelVal 1 y'))).source
    rw [hpt]; exact mem_chart_source _ _
  set L : φ.model.E 0 →L[ℝ] (Fin 3 → E2) :=
    p1Tri.comp (ContinuousLinearMap.fst ℝ (E2 × E2 × E2) _) with hL
  have hD : HasFDerivAt ((baseChart Homeomorph.ulift y') ∘ p1SmEv hA δ h0 hmono r ∘ φ.symm) L
      (φ z) := by
    refine L.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds (φ.mapsTo_model _ hx)] with v hv
    change manifoldChart (powModel E2 3) Homeomorph.ulift
      (chartAt (ModelPi fun _ : Fin 3 => E2)
        (Homeomorph.ulift ((powMPolyfold E2 S2 3).levelVal 1 y')))
      (p1SmEv hA δ h0 hmono r (φ.symm v)) = p1Tri v.1
    rw [hpt]
    exact p1SmEv_chart hA δ h0 hmono hr z.1 v hv
  exact t4zl_tangentChartMap_of_hasFDerivAt (p1SmEv_isScSmoothMap hA δ h0 hmono hr) hφ hO hrel
    (isChart_baseChart Homeomorph.ulift y') hαb hx hfx hD

/-- **`ev^*τ` on the coordinate frame of `Conf₃ × {0}`**: at `(p, ξ) ∈ O_sm` with
`p ∈ (dom χ̂)³`, tangent vectors `α_j` whose chart vectors in the product chart are
`((Dχ̂³)⁻¹ B_j, 0)` give `(ev^*τ)(α) = β₁(χ̂ p₁) β₂(χ̂ p₂) β₃(χ̂ p₃)`. -/
theorem p1SmEv_evalFamily_frame (D : P1DiscData) {r : ℝ} (hr : 0 < r)
    {z : p1SmO hA δ h0 hmono r} (hχ : ∀ i, p1Pt z.1 i ∈ t4fChi.source)
    {α : Fin 6 → (p1SmPoly hA δ h0 hmono hr).TangentSpace}
    (hαb : ∀ j, (p1SmPoly hA δ h0 hmono hr).levelVal 1
      ((p1SmPoly hA δ h0 hmono hr).tangentProj (α j)) = z)
    (hαv : ∀ j, (MPolyfold.chartVec (p1SmChart_isChart hA δ h0 hmono hr z.1) (α j)).1 =
      p1Lp z.1 (p1Basis j)) :
    MPolyfold.evalFamily (MPolyfold.formPullback (p1SmEv_isScSmoothMap hA δ h0 hmono hr)
      (formFamily Homeomorph.ulift D.form)) α = ∏ i, D.β i (t4fChi (p1Pt z.1 i)) :=
  p1ev_evalFamily_frame D (p1SmEv_isScSmoothMap hA δ h0 hmono hr) hαb hχ fun j y' hy' => by
    rw [p1SmEv_tangentChartMap hA δ h0 hmono hr (hαb j) y' hy', hαv j, p1Tri_p1Lp]
    rfl

end SmFrame

/-! ## 5. The coordinates `(ℝ²)³ ≅ ℝ⁶` of the basis `B` -/

/-- **The coordinates of the basis `B = p1Basis`**: `(ℝ²)³ ≅ ℝ⁶`, `∑ uⱼ Bⱼ ↦ u`. -/
abbrev p1Coord : (Fin 3 → E2) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  p1Basis.equivFunL.trans (EuclideanSpace.equiv (Fin 6) ℝ).symm

/-- The coordinates send `Bⱼ` to `eⱼ`. -/
theorem p1Coord_symm_single (j : Fin 6) :
    p1Coord.symm (EuclideanSpace.single j 1) = p1Basis j := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext k
  simp [Finsupp.single_apply, eq_comm]

/-- `Fin 3 × Fin 2 ≃ Fin 6`, `(i, a) ↦ 2i + a`. -/
abbrev p1E6 : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv

/-- The coordinate `k = (i, a)` of `x ∈ (ℝ²)³` is the `a`-th coordinate of `xᵢ`. -/
theorem p1Coord_apply (x : Fin 3 → E2) (k : Fin 6) :
    p1Coord x k = x (p1E6.symm k).1 (p1E6.symm k).2 := by
  change p1Basis.repr x k = _
  rw [p1Basis, Module.Basis.repr_reindex_apply, Pi.basis_repr]
  rfl

/-- Uncurrying `(Fin 3 → Fin 2 → ℝ) → (Fin 3 × Fin 2 → ℝ)` preserves the volume. -/
theorem p1_measurePreserving_uncurry :
    MeasurePreserving (fun (x : Fin 3 → Fin 2 → ℝ) (p : Fin 3 × Fin 2) => x p.1 p.2)
      volume volume := by
  have hm : Measurable fun (x : Fin 3 → Fin 2 → ℝ) (p : Fin 3 × Fin 2) => x p.1 p.2 :=
    measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hm, ?_⟩
  rw [volume_pi (α := fun _ : Fin 3 × Fin 2 => ℝ)]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun (x : Fin 3 → Fin 2 → ℝ) (p : Fin 3 × Fin 2) => x p.1 p.2) ⁻¹' univ.pi s =
      univ.pi fun i => univ.pi fun a => s (i, a) := by
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, Prod.forall]
  rw [e, volume_pi, Measure.pi_pi]
  simp_rw [volume_pi, Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- **The coordinates `(ℝ²)³ ≅ ℝ⁶` of `B` preserve the volume.** -/
theorem measurePreserving_p1Coord : MeasurePreserving p1Coord volume volume := by
  have h1 : MeasurePreserving (fun (x : Fin 3 → E2) (i : Fin 3) => (x i).ofLp) volume volume :=
    volume_preserving_pi fun _ => PiLp.volume_preserving_ofLp (Fin 2)
  have h3 := volume_measurePreserving_piCongrLeft (fun _ : Fin 6 => ℝ) p1E6
  have h4 := PiLp.volume_preserving_toLp (Fin 6)
  have h := h4.comp (h3.comp (p1_measurePreserving_uncurry.comp h1))
  have e : (p1Coord : (Fin 3 → E2) → EuclideanSpace ℝ (Fin 6)) =
      (WithLp.toLp 2) ∘ (MeasurableEquiv.piCongrLeft (fun _ : Fin 6 => ℝ) p1E6) ∘
        (fun (x : Fin 3 → Fin 2 → ℝ) (p : Fin 3 × Fin 2) => x p.1 p.2) ∘
          fun (x : Fin 3 → E2) (i : Fin 3) => (x i).ofLp := by
    funext x
    ext k
    rw [p1Coord_apply]
    simp only [Function.comp_apply, PiLp.toLp_apply]
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rfl
  rw [e]
  exact h

/-- **`μ_B = Lebesgue`**: the Haar measure of the basis `B = p1Basis` of `(ℝ²)³` is the volume. -/
theorem p1Basis_addHaar_eq_volume : p1Basis.addHaar = (volume : Measure (Fin 3 → E2)) := by
  have hB : Measure.map p1Coord p1Basis.addHaar = volume := by
    rw [Module.Basis.map_addHaar, ← (EuclideanSpace.basisFun (Fin 6) ℝ).addHaar_eq_volume]
    congr 1
    refine Module.Basis.eq_of_apply_eq fun j => ?_
    rw [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      ← p1Coord_symm_single j]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  refine p1Coord.toHomeomorph.toMeasurableEquiv.map_measurableEquiv_injective ?_
  change Measure.map p1Coord _ = Measure.map p1Coord _
  rw [hB, measurePreserving_p1Coord.map_eq]

end GWMemoir
