import GWMemoir.S2QChart

/-!
# The section `f_u` at a smooth centre `u : S² → Q`, read in two charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and §3.1
(p. 66), on `sphere3`, a finite-dimensional target manifold `Q` with a local addition `L` and an
almost complex structure `J`, at a smooth centre `u : S² → Q`.  In the disc `i` with centre `z`
the point `q = ψ_z⁻¹ x` of the surface is read in the chart `ψ_z` of `S²`, the value `u(q)` and
the section `η(q) ∈ T_{u(q)} Q` in the chart `φ_w` of `Q` at `w = u(z)` (the disc coordinates of
the section atlas).  Write `U = φ_w ∘ u ∘ ψ_z⁻¹` (`qU`) and `c̃(x) = Γ_{u(q) → w} η(q)` (`qC`).

* `qU`, `qUDom`, `contDiffOn_qU`;
* **`q_mfderiv_of_chart2`**: derivatives of maps `S² → Q` read in two charts;
* **`q_formAt_eq`**: where `(U x, c̃ x) ∈ qDom w`, `f_u(η)` read in the two charts is
  `qGam (U x, c̃ x)⁻¹ ∘ ½ (DW + J̃(W x) ∘ DW ∘ j̃(x))`, `W = qE w (U, c̃)`,
  `DW = D₁ qE ∘ DU + D₂ qE ∘ Dc̃`;
* **`q_formDiscRep_eq`**: the disc representative of `f_u(η)`;
* `qPm`, `qQm`, **`q_form_decomp`**: the form is affine in `Dc̃(x)`, both parts smooth on the
  open set `qGoodU J L u z`;
* **`exists_q_eps`**, **`qFu_isAntiOff_small`**: a uniform size on the discs, and `f_u(η)` lies
  in the fibre at `u` for small `η`;
* `qgP`, `qgQ`, **`contDiff_qgP`**, **`contDiff_qgQ`**: the cut-off coefficients, smooth
  functions of the `2 + dim Q` variables `(p, c)` vanishing at `0`, as asked by `NcAny.compHVP`.

For `Q = S²` with the radial local addition this is `GWMemoir.S2DegLin.s2_formAt_eq` and the
coefficients of `GWMemoir.S2DegLinChart`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The centre read in two charts -/

section Map

variable (u : sphere3.S → Q)

/-- `u` read from the chart at `z` to the chart at `u z`: `U = φ_{u z} ∘ u ∘ ψ_z⁻¹`. -/
def qU (z : S2) (x : E2) : E :=
  extChartAt 𝓘(ℝ, E) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x))

/-- The open set where `u` maps into the chart at `u z`. -/
def qUDom (z : S2) : Set E2 :=
  {x | u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E) (u z)).source}

/-- The derivative `DU(x)`. -/
def qDU (z : S2) (x : E2) : E2 →L[ℝ] E := fderiv ℝ (qU (E := E) u z) x

/-- The point `(U x, c)` at which the chart functions of the target are evaluated. -/
def qY (z : S2) (xc : E2 × E) : E × E := (qU (E := E) u z xc.1, xc.2)

variable {u}

lemma isOpen_qUDom (hu : Continuous u) (z : S2) : IsOpen (qUDom (E := E) u z) :=
  (isOpen_extChartAt_source (u z)).preimage (hu.comp (contMDiff_s2_symm z).continuous)

lemma contDiffOn_qU (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (z : S2) :
    ContDiffOn ℝ ∞ (qU (E := E) u z) (qUDom (E := E) u z) := by
  have h := (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := u z)).comp
    (hu.comp (contMDiff_s2_symm z)).contMDiffOn (s := qUDom (E := E) u z) fun x hx => by
      rw [← extChartAt_source 𝓘(ℝ, E)]; exact hx
  exact contMDiffOn_iff_contDiffOn.1 h

lemma contDiffOn_qDU (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (z : S2) :
    ContDiffOn ℝ ∞ (qDU (E := E) u z) (qUDom (E := E) u z) :=
  (contDiffOn_qU hu z).fderiv_of_isOpen (isOpen_qUDom hu.continuous z) (by simp)

lemma differentiableAt_qU (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {z : S2} {x : E2}
    (hx : x ∈ qUDom (E := E) u z) : DifferentiableAt ℝ (qU (E := E) u z) x :=
  ((contDiffOn_qU hu z).contDiffAt ((isOpen_qUDom hu.continuous z).mem_nhds hx)).differentiableAt
    (by simp)

lemma qU_symm {z : S2} {x : E2} (hx : x ∈ qUDom (E := E) u z) :
    (extChartAt 𝓘(ℝ, E) (u z)).symm (qU (E := E) u z x) = u ((extChartAt 𝓘(ℝ, E2) z).symm x) :=
  (extChartAt 𝓘(ℝ, E) (u z)).left_inv hx

lemma qU_mem_target {z : S2} {x : E2} (hx : x ∈ qUDom (E := E) u z) :
    qU (E := E) u z x ∈ (extChartAt 𝓘(ℝ, E) (u z)).target :=
  (extChartAt 𝓘(ℝ, E) (u z)).map_source hx

lemma contDiffOn_qY (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (z : S2) :
    ContDiffOn ℝ ∞ (qY (E := E) u z) (qUDom (E := E) u z ×ˢ univ) :=
  ((contDiffOn_qU hu z).comp contDiff_fst.contDiffOn fun _ h => h.1).prodMk
    contDiff_snd.contDiffOn

/-- On the closed set `KP` of a disc, the point lies in `qUDom` (`DiscsInCharts`). -/
lemma place_mem_qUDom {A : SectionAtlas (E := E) sphere3 u} (hA : DiscsInCharts A)
    (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ KP) :
    sphere3.place (A.center i) (A.ε i) p ∈ qUDom (E := E) u (A.center i) :=
  hA i p hp

end Map

/-! ## 2. Derivatives read in two charts -/

section Chart

/-- **Reading a derivative in two charts**: if `f(ψ_z⁻¹ x') = φ_w⁻¹(F x')` near `x` with `F`
differentiable at `x` and `F x` in the chart target, then `f` is differentiable at
`q = ψ_z⁻¹ x` and `Γ_{f(q) → w} ∘ Tf(q) ∘ Γ_{z → q} = DF(x)`. -/
theorem q_mfderiv_of_chart2 (z : S2) (w : Q) {f : S2 → Q} {F : E2 → E} {x : E2}
    (hF : DifferentiableAt ℝ F x) (hFt : F x ∈ (extChartAt 𝓘(ℝ, E) w).target)
    (hE : ∀ᶠ x' in 𝓝 x, f ((extChartAt 𝓘(ℝ, E2) z).symm x') =
      (extChartAt 𝓘(ℝ, E) w).symm (F x')) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) f ((extChartAt 𝓘(ℝ, E2) z).symm x) ∧
      (tangentCoordChange 𝓘(ℝ, E) (f ((extChartAt 𝓘(ℝ, E2) z).symm x)) w
          (f ((extChartAt 𝓘(ℝ, E2) z).symm x))).comp
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f ((extChartAt 𝓘(ℝ, E2) z).symm x)).comp
          (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
            ((extChartAt 𝓘(ℝ, E2) z).symm x))) = fderiv ℝ F x := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set ψ' := extChartAt 𝓘(ℝ, E) w
  set q := ψ.symm x
  have hq : q ∈ ψ.source := s2_symm_mem_source z x
  have hψq : ψ q = x := ψ.right_inv (s2_mem_target z x)
  have hfq : f q = ψ'.symm (F x) := hE.self_of_nhds
  have hfs : f q ∈ ψ'.source := by rw [hfq]; exact q_symm_mem_source w hFt
  have hfe : f =ᶠ[𝓝 q] (ψ'.symm ∘ F ∘ ψ) := by
    have h1 : ∀ᶠ y in 𝓝 q, f (ψ.symm (ψ y)) = ψ'.symm (F (ψ y)) :=
      (continuousAt_extChartAt' hq).eventually (by rw [hψq]; exact hE)
    filter_upwards [h1, (isOpen_extChartAt_source z).mem_nhds hq] with y h1 h2
    rw [ψ.left_inv h2] at h1
    exact h1
  have hc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ q := s2_mdifferentiableAt_chart z q hq
  have hF' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) F (ψ q) := by
    rw [hψq]; exact hF.mdifferentiableAt
  have hFc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (F ∘ ψ) q := hF'.comp q hc
  have hFt' : (F ∘ ψ) q ∈ ψ'.target := by
    simp only [Function.comp_apply, hψq]; exact hFt
  have hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ'.symm ((F ∘ ψ) q) :=
    q_mdifferentiableAt_symm w hFt'
  refine ⟨(hs.comp q hFc).congr_of_eventuallyEq hfe, ?_⟩
  rw [hfe.mfderiv_eq, mfderiv_comp q hs hFc, mfderiv_comp q hF' hc, mfderiv_eq_fderiv,
    Function.comp_apply]
  rw [q_mfderiv_symm w (by rw [hψq]; exact hFt), s2_mfderiv_chart z q hq, hψq, ← hfq]
  refine ContinuousLinearMap.ext fun v => ?_
  change tangentCoordChange 𝓘(ℝ, E) (f q) w (f q) (tangentCoordChange 𝓘(ℝ, E) w (f q) (f q)
    (fderiv ℝ F x (tangentCoordChange 𝓘(ℝ, E2) q z q (tangentCoordChange 𝓘(ℝ, E2) z q q v)))) = _
  rw [q_tcc_inv' w _ hfs, s2_tcc_inv' z q hq]

/-- The algebra behind `q_formAt_eq`, with different trivializations on the two sides. -/
lemma q_form_alg2 (Av B B' Γ G Je : E →L[ℝ] E) (Td Ad jq : E2 →L[ℝ] E2) (T : E2 →L[ℝ] E)
    (hTA : ∀ v, Td (Ad v) = v) (hB : ∀ v, B' (B v) = v)
    (hinv : Ring.inverse G = Av ∘L Ring.inverse Γ ∘L B') :
    Av ∘L (Ring.inverse Γ ∘L ((1 / 2 : ℝ) • (T + Je ∘L T ∘L jq))) ∘L Td =
      Ring.inverse G ∘L ((1 / 2 : ℝ) • (B ∘L T ∘L Td +
        (B ∘L Je ∘L B') ∘L (B ∘L T ∘L Td) ∘L (Ad ∘L jq ∘L Td))) := by
  rw [hinv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
    map_smul, map_add, hB, hTA]

variable (L : LocalAddition E Q)

/-- Moving the base point of `ex` along an equation. -/
lemma q_ex_base (w : Q) {a b : Q} (h : a = b) (c : E) :
    L.ex ⟨a, tangentCoordChange 𝓘(ℝ, E) w a a c⟩ =
      L.ex ⟨b, tangentCoordChange 𝓘(ℝ, E) w b b c⟩ := by
  subst h; rfl

/-- Moving the base point of the transport along an equation. -/
lemma q_transport_base (J : AlmostComplexStructure E Q) (w : Q) {a b : Q} (h : a = b)
    (c : E) :
    (L.transport J a (tangentCoordChange 𝓘(ℝ, E) w a a c)).comp
        (tangentCoordChange 𝓘(ℝ, E) w a a) =
      (L.transport J b (tangentCoordChange 𝓘(ℝ, E) w b b c)).comp
        (tangentCoordChange 𝓘(ℝ, E) w b b) := by
  subst h; rfl

lemma q_isUnit_transport_base (J : AlmostComplexStructure E Q) (w : Q) {a b : Q}
    (h : a = b) (c : E)
    (hu : IsUnit (L.transport J a (tangentCoordChange 𝓘(ℝ, E) w a a c))) :
    IsUnit (L.transport J b (tangentCoordChange 𝓘(ℝ, E) w b b c)) := by
  subst h; exact hu

end Chart

/-! ## 3. The section in the two charts -/

section Form

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (u : sphere3.S → Q)

/-- The section `η` read in the chart at `u z`: `c̃(x) = Γ_{u(q) → u(z)} η(q)`, `q = ψ_z⁻¹ x`. -/
def qC (z : S2) (η : Section E sphere3) (x : E2) : E :=
  tangentCoordChange 𝓘(ℝ, E) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (u z)
    (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (η ((extChartAt 𝓘(ℝ, E2) z).symm x))

/-- The local addition along `η`, read in the two charts: `W(x) = qE w (U x, c̃ x)`. -/
def qW (z : S2) (η : Section E sphere3) (x : E2) : E :=
  qE L (u z) (qU (E := E) u z x, qC u z η x)

variable {u}

lemma qC_tcc {z : S2} (η : Section E sphere3) {x : E2} (hx : x ∈ qUDom (E := E) u z) :
    tangentCoordChange 𝓘(ℝ, E) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x))
      (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (qC u z η x) =
        η ((extChartAt 𝓘(ℝ, E2) z).symm x) :=
  q_tcc_inv (u z) _ hx _

lemma qEx_qC {z : S2} (η : Section E sphere3) {x : E2} (hx : x ∈ qUDom (E := E) u z) :
    qEx L (u z) (qU (E := E) u z x, qC u z η x) =
      L.ex ⟨u ((extChartAt 𝓘(ℝ, E2) z).symm x), η ((extChartAt 𝓘(ℝ, E2) z).symm x)⟩ := by
  rw [qEx_eq L (u z) (xc := (qU (E := E) u z x, qC u z η x)) (qU_mem_target hx)]
  dsimp only
  rw [q_ex_base L (u z) (qU_symm hx)]
  exact congrArg (fun v => L.ex ⟨u ((extChartAt 𝓘(ℝ, E2) z).symm x), v⟩) (qC_tcc η hx)

/-- The derivative `DW(x) = D₁ qE (U x, c̃ x) ∘ DU(x) + D₂ qE (U x, c̃ x) ∘ Dc̃(x)`. -/
lemma fderiv_qW {z : S2} (η : Section E sphere3) {x : E2}
    (hdom : (qU (E := E) u z x, qC u z η x) ∈ qDom L (u z))
    (hdU : DifferentiableAt ℝ (qU (E := E) u z) x)
    (hd : DifferentiableAt ℝ (qC u z η) x) :
    DifferentiableAt ℝ (qW L u z η) x ∧ fderiv ℝ (qW L u z η) x =
      (qD1 L (u z) (qU (E := E) u z x, qC u z η x)).comp (fderiv ℝ (qU (E := E) u z) x) +
        (qD2 L (u z) (qU (E := E) u z x, qC u z η x)).comp (fderiv ℝ (qC u z η) x) := by
  have hp : HasFDerivAt (fun x' => (qU (E := E) u z x', qC u z η x'))
      ((fderiv ℝ (qU (E := E) u z) x).prod (fderiv ℝ (qC u z η) x)) x :=
    hdU.hasFDerivAt.prodMk hd.hasFDerivAt
  have hE := (differentiableAt_qE L (u z) hdom).hasFDerivAt
  have h := hE.comp x hp
  refine ⟨h.differentiableAt, ?_⟩
  rw [show qW L u z η = qE L (u z) ∘ fun x' => (qU (E := E) u z x', qC u z η x') from rfl, h.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    _root_.add_apply, qD1, qD2, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Near `x`, the local addition along `η` is `φ_w⁻¹ ∘ W ∘ ψ_z`. -/
lemma qW_eventually (hu : Continuous u) {z : S2} (η : Section E sphere3) {x : E2}
    (hU : x ∈ qUDom (E := E) u z) (hdom : (qU (E := E) u z x, qC u z η x) ∈ qDom L (u z))
    (hcU : ContinuousAt (qU (E := E) u z) x) (hc : ContinuousAt (qC u z η) x) :
    ∀ᶠ x' in 𝓝 x, L.ex ⟨u ((extChartAt 𝓘(ℝ, E2) z).symm x'),
      η ((extChartAt 𝓘(ℝ, E2) z).symm x')⟩ =
        (extChartAt 𝓘(ℝ, E) (u z)).symm (qW L u z η x') := by
  have h1 : ∀ᶠ x' in 𝓝 x, (qU (E := E) u z x', qC u z η x') ∈ qDom L (u z) :=
    (hcU.prodMk hc).preimage_mem_nhds ((isOpen_qDom L (u z)).mem_nhds hdom)
  filter_upwards [h1, (isOpen_qUDom hu z).mem_nhds hU] with x' hx' hU'
  rw [qW, qE_symm L (u z) hx', qEx_qC L η hU']

variable (u)

/-- **The section `f_u(η)` read in the two charts**: where `x ∈ qUDom`, `(U x, c̃ x) ∈ qDom w`
and `U`, `c̃` are differentiable at `x`, `f_u(η)` at `q = ψ_z⁻¹ x` read from the chart at `z` to
the chart at `w = u z` is `qGam (U x, c̃ x)⁻¹ ∘ ½ (D + J̃(W x) ∘ D ∘ j̃(x))`, `D = DW(x)`. -/
theorem q_formAt_eq (hu : Continuous u) (z : S2) (η : Section E sphere3) {x : E2}
    (hU : x ∈ qUDom (E := E) u z) (hdom : (qU (E := E) u z x, qC u z η x) ∈ qDom L (u z))
    (hdU : DifferentiableAt ℝ (qU (E := E) u z) x) (hd : DifferentiableAt ℝ (qC u z η) x) :
    formAt u z (qFu J L u η) ((extChartAt 𝓘(ℝ, E2) z).symm x) =
      Ring.inverse (qGam J L (u z) (qU (E := E) u z x, qC u z η x)) ∘L ((1 / 2 : ℝ) •
        (fderiv ℝ (qW L u z η) x + (qJ J (u z) (qW L u z η x)) ∘L (fderiv ℝ (qW L u z η) x) ∘L
          s2J jStd z x)) := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set w := u z
  set q := ψ.symm x
  set g : S2 → Q := fun y => L.ex ⟨u y, η y⟩
  have hq : q ∈ ψ.source := s2_symm_mem_source z x
  have huq : u q ∈ (extChartAt 𝓘(ℝ, E) w).source := hU
  have he : qEx L w (qU (E := E) u z x, qC u z η x) = g q := qEx_qC L η hU
  have hes : g q ∈ (extChartAt 𝓘(ℝ, E) w).source := by rw [← he]; exact qDom_ex hdom
  obtain ⟨-, hD⟩ := q_mfderiv_of_chart2 z w (f := g) (fderiv_qW L η hdom hdU hd).1
    (qE_mem_target L w hdom)
    (qW_eventually L hu η hU hdom hdU.continuousAt hd.continuousAt)
  have hUq : (extChartAt 𝓘(ℝ, E) w).symm (qU (E := E) u z x) = u q := qU_symm hU
  have hG : qGam J L w (qU (E := E) u z x, qC u z η x) = (qTccUnit w (g q) hes : E →L[ℝ] E) *
      L.transport J (u q) (η q) * ((qTccUnit w (u q) huq)⁻¹ : (E →L[ℝ] E)ˣ) := by
    rw [qGam_eq J L w hdom]
    change _ = (tangentCoordChange 𝓘(ℝ, E) (g q) w (g q)).comp
      ((L.transport J (u q) (η q)).comp (tangentCoordChange 𝓘(ℝ, E) w (u q) (u q)))
    dsimp only
    rw [q_transport_base L J w hUq, he, qC_tcc η hU]
  have hinv : Ring.inverse (qGam J L w (qU (E := E) u z x, qC u z η x)) =
      (tangentCoordChange 𝓘(ℝ, E) (u q) w (u q)).comp
        ((Ring.inverse (L.transport J (u q) (η q))).comp
          (tangentCoordChange 𝓘(ℝ, E) w (g q) (g q))) := by
    rw [hG, s2_inverse_conj, inv_inv]
    rfl
  have hJe : qJ J w (qW L u z η x) = (tangentCoordChange 𝓘(ℝ, E) (g q) w (g q)).comp
      ((J.J (g q)).comp (tangentCoordChange 𝓘(ℝ, E) w (g q) (g q))) := by
    rw [qJ, qW, qE_symm L w hdom, he]; rfl
  have hjq : s2J jStd z x = (tangentCoordChange 𝓘(ℝ, E2) q z q).comp
      ((jStd.J q).comp (tangentCoordChange 𝓘(ℝ, E2) z q q)) := rfl
  rw [hjq, hJe, ← hD]
  exact q_form_alg2 (tangentCoordChange 𝓘(ℝ, E) (u q) w (u q))
    (tangentCoordChange 𝓘(ℝ, E) (g q) w (g q)) (tangentCoordChange 𝓘(ℝ, E) w (g q) (g q))
    (L.transport J (u q) (η q)) (qGam J L w (qU (E := E) u z x, qC u z η x)) (J.J (g q))
    (tangentCoordChange 𝓘(ℝ, E2) z q q) (tangentCoordChange 𝓘(ℝ, E2) q z q) (jStd.J q)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) g q) (s2_tcc_inv z q hq) (q_tcc_inv w (g q) hes) hinv

end Form

/-! ## 4. In the disc coordinates -/

section Disc

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) {u : sphere3.S → Q}
  (A : SectionAtlas (E := E) sphere3 u)

lemma cU_eq_qC (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (η : Section E sphere3)
    (p : ℝ × ℝ) :
    cU A i k η p = crd k (qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) := rfl

/-- `c̃` is rebuilt from the disc coordinates: `c̃(x) = ∑_k c_{i,k}(placeInv x) b_k`. -/
lemma qC_eq_sum (i : Fin A.nd) (η : Section E sphere3) (hε : A.ε i ≠ 0) (x : E2) :
    qC u (A.center i) η x =
      ∑ k, cU A i k η (placeInv (X := sphere3) (A.center i) (A.ε i) x) •
        Module.finBasis ℝ E k := by
  simp only [cU_eq_qC, place_placeInv _ hε]
  conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr (qC u (A.center i) η x)]
  rfl

/-- **The derivative of `c̃` from the disc coordinates.** -/
theorem qC_hasFDerivAt (i : Fin A.nd) (η : Section E sphere3) (hε : A.ε i ≠ 0)
    {p : ℝ × ℝ} (hd : ∀ k, DifferentiableAt ℝ (cU A i k η) p) :
    DifferentiableAt ℝ (qC u (A.center i) η) (sphere3.place (A.center i) (A.ε i) p) ∧
      ∀ d : Fin 2, fderiv ℝ (qC u (A.center i) η) (sphere3.place (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1) =
          (A.ε i)⁻¹ • ∑ k, fderiv ℝ (cU A i k η) p (dir2 d) • Module.finBasis ℝ E k := by
  set z := A.center i
  set ε := A.ε i
  set x := sphere3.place z ε p
  set g : ℝ × ℝ → E := fun p' => ∑ k, cU A i k η p' • Module.finBasis ℝ E k
  have hpx : placeInv (X := sphere3) z ε x = p := placeInv_place z hε p
  have hgd : DifferentiableAt ℝ g p :=
    DifferentiableAt.fun_sum fun k _ => (hd k).smul_const _
  have he : qC u z η = g ∘ placeInv (X := sphere3) z ε := funext (qC_eq_sum A i η hε)
  have hpi : DifferentiableAt ℝ (placeInv (X := sphere3) z ε) x :=
    (contDiff_placeInv (X := sphere3) z ε).differentiable (by simp) x
  have hdiff : DifferentiableAt ℝ (qC u z η) x := by
    rw [he]; exact (hpx ▸ hgd).comp x hpi
  refine ⟨hdiff, fun d => ?_⟩
  have hcp : qC u z η ∘ sphere3.place z ε = g := by
    funext p'; simp only [Function.comp_apply, he, placeInv_place z hε p']
  have h1 : fderiv ℝ (qC u z η ∘ sphere3.place z ε) p (dir2 d) =
      ε • fderiv ℝ (qC u z η) x (EuclideanSpace.single d 1) := by
    rw [fderiv_comp p hdiff (hasFDerivAt_place z ε p).differentiableAt,
      ContinuousLinearMap.comp_apply, fderiv_place_dir, map_smul]
  have h2 : fderiv ℝ g p (dir2 d) = ∑ k, fderiv ℝ (cU A i k η) p (dir2 d) •
      Module.finBasis ℝ E k := by
    have : HasFDerivAt g (∑ k, (fderiv ℝ (cU A i k η) p).smulRight (Module.finBasis ℝ E k)) p :=
      HasFDerivAt.fun_sum fun k _ => (hd k).hasFDerivAt.smul_const _
    rw [this.fderiv, _root_.sum_apply]
    rfl
  rw [hcp, h2] at h1
  rw [h1, smul_smul, inv_mul_cancel₀ hε, one_smul]

/-- **The disc representative of `f_u(η)` at a smooth centre `u : S² → Q`.** -/
theorem q_formDiscRep_eq (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) (η : Section E sphere3) (hε : A.ε i ≠ 0) {p : ℝ × ℝ}
    (hU : sphere3.place (A.center i) (A.ε i) p ∈ qUDom (E := E) u (A.center i))
    (hdom : (qU (E := E) u (A.center i) (sphere3.place (A.center i) (A.ε i) p),
      qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) ∈ qDom L (u (A.center i)))
    (hd : ∀ k, DifferentiableAt ℝ (cU A i k η) p) :
    formDiscRep A i d k (qFu J L u η) p = discCut p * crd k
      ((Ring.inverse (qGam J L (u (A.center i))
          (qU (E := E) u (A.center i) (sphere3.place (A.center i) (A.ε i) p),
            qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p))) ∘L
        ((1 / 2 : ℝ) •
          (fderiv ℝ (qW L u (A.center i) η) (sphere3.place (A.center i) (A.ε i) p) +
          (qJ J (u (A.center i)) (qW L u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)))
            ∘L (fderiv ℝ (qW L u (A.center i) η) (sphere3.place (A.center i) (A.ε i) p)) ∘L
              s2J jStd (A.center i) (sphere3.place (A.center i) (A.ε i) p))))
        (EuclideanSpace.single d 1)) := by
  have h := q_formAt_eq J L u hu.continuous (A.center i) η hU hdom (differentiableAt_qU hu hU)
    (qC_hasFDerivAt A i η hε hd).1
  simp only [formDiscRep]
  rw [← h]
  rfl

end Disc

/-! ## 5. The decomposition of the form in the two charts -/

section Decomp

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (u : sphere3.S → Q) (z : S2)

/-- The part of the form that does not involve `Dc̃`:
`Γ̃⁻¹ ½ (D₁ DU + J̃(E) D₁ DU j̃)` at `(U x, c)`. -/
def qPm (xc : E2 × E) : E2 →L[ℝ] E :=
  Ring.inverse (qGam J L (u z) (qY (E := E) u z xc)) ∘L ((1 / 2 : ℝ) •
    ((qD1 L (u z) (qY (E := E) u z xc)).comp (qDU (E := E) u z xc.1) +
      (qJ J (u z) (qE L (u z) (qY (E := E) u z xc))) ∘L ((qD1 L (u z) (qY (E := E) u z xc)).comp
        (qDU (E := E) u z xc.1)) ∘L s2J jStd z xc.1))

/-- The part of the form that is linear in `T = Dc̃`: `Γ̃⁻¹ ½ (D₂ T + J̃(E) D₂ T j̃)` at
`(U x, c)`. -/
def qQm (xc : E2 × E) (T : E2 →L[ℝ] E) : E2 →L[ℝ] E :=
  Ring.inverse (qGam J L (u z) (qY (E := E) u z xc)) ∘L ((1 / 2 : ℝ) •
    ((qD2 L (u z) (qY (E := E) u z xc)).comp T +
      (qJ J (u z) (qE L (u z) (qY (E := E) u z xc))) ∘L
        ((qD2 L (u z) (qY (E := E) u z xc)).comp T) ∘L
        s2J jStd z xc.1))

lemma qQm_add (xc : E2 × E) (T T' : E2 →L[ℝ] E) :
    qQm J L u z xc (T + T') = qQm J L u z xc T + qQm J L u z xc T' := by
  ext1 v
  simp only [qQm, ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, smul_add, map_smul]
  abel

lemma qQm_smul (xc : E2 × E) (a : ℝ) (T : E2 →L[ℝ] E) :
    qQm J L u z xc (a • T) = a • qQm J L u z xc T := by
  ext1 v
  simp only [qQm, ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, map_add, smul_add, map_smul]
  rw [smul_comm a (1 / 2 : ℝ), smul_comm a (1 / 2 : ℝ)]

lemma qQm_sum {κ : Type} (s : Finset κ) (xc : E2 × E) (a : κ → ℝ)
    (T : κ → E2 →L[ℝ] E) :
    qQm J L u z xc (∑ t ∈ s, a t • T t) = ∑ t ∈ s, a t • qQm J L u z xc (T t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := qQm_smul J L u z xc 0 0
    rwa [zero_smul, zero_smul] at h
  | insert a' s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, qQm_add, qQm_smul, ih]

/-- **The form in the two charts is affine in `Dc̃`.** -/
theorem q_form_decomp (x : E2) (c : E) (T : E2 →L[ℝ] E) :
    Ring.inverse (qGam J L (u z) (qU (E := E) u z x, c)) ∘L ((1 / 2 : ℝ) •
      (((qD1 L (u z) (qU u z x, c)).comp (qDU (E := E) u z x) +
        (qD2 L (u z) (qU u z x, c)).comp T) +
        (qJ J (u z) (qE L (u z) (qU (E := E) u z x, c))) ∘L
          ((qD1 L (u z) (qU u z x, c)).comp (qDU (E := E) u z x) +
            (qD2 L (u z) (qU u z x, c)).comp T)
            ∘L s2J jStd z x)) =
      qPm J L u z (x, c) + qQm J L u z (x, c) T := by
  ext1 v
  simp only [qPm, qQm, qY, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    _root_.add_apply, map_add, smul_add]
  abel

/-- The open set where `u` maps into the chart, the local addition stays in the chart and the
transport is invertible. -/
def qGoodU : Set (E2 × E) := (qUDom (E := E) u z ×ˢ univ) ∩ qY (E := E) u z ⁻¹' qGood J L (u z)

variable {J L u z}

lemma isOpen_qGoodU (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) : IsOpen (qGoodU J L u z) :=
  (contDiffOn_qY hu z).continuousOn.isOpen_inter_preimage
    ((isOpen_qUDom hu.continuous z).prod isOpen_univ) (isOpen_qGood J L (u z))

lemma qGoodU_fst {xc : E2 × E} (h : xc ∈ qGoodU J L u z) : xc.1 ∈ qUDom (E := E) u z := h.1.1

lemma qGoodU_Y {xc : E2 × E} (h : xc ∈ qGoodU J L u z) :
    qY (E := E) u z xc ∈ qGood J L (u z) := h.2

variable (J L u z)

lemma contDiff_qjfst : ContDiff ℝ ∞ (fun xc : E2 × E => s2J jStd z xc.1) :=
  (contDiff_s2J jStd z).comp contDiff_fst

theorem contDiffOn_qPm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    ContDiffOn ℝ ∞ (qPm J L u z) (qGoodU J L u z) := by
  have hY := (contDiffOn_qY hu z).mono fun _ h => (h : _ ∈ qGoodU J L u z).1
  have hG := (contDiffOn_qGamInv J L (u z)).comp hY fun _ h => qGoodU_Y h
  have hD1 := ((contDiffOn_qD1 L (u z)).mono (qGood_sub J L (u z))).comp hY
    fun _ h => qGoodU_Y h
  have hJE := ((contDiffOn_qJE J L (u z)).mono (qGood_sub J L (u z))).comp hY
    fun _ h => qGoodU_Y h
  have hDU := (contDiffOn_qDU hu z).comp contDiff_fst.contDiffOn
    (s := qGoodU J L u z) fun _ h => qGoodU_fst h
  have hj := (contDiff_qjfst z).contDiffOn (s := qGoodU J L u z)
  exact hG.clm_comp (((hD1.clm_comp hDU).add ((hJE.clm_comp (hD1.clm_comp hDU)).clm_comp
    hj)).const_smul _)

theorem contDiffOn_qQm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (T : E2 →L[ℝ] E) :
    ContDiffOn ℝ ∞ (fun xc => qQm J L u z xc T) (qGoodU J L u z) := by
  have hY := (contDiffOn_qY hu z).mono fun _ h => (h : _ ∈ qGoodU J L u z).1
  have hG := (contDiffOn_qGamInv J L (u z)).comp hY fun _ h => qGoodU_Y h
  have hD2 := (((contDiffOn_qD2 L (u z)).mono (qGood_sub J L (u z))).comp hY
    fun _ h => qGoodU_Y h).clm_comp (contDiffOn_const (c := T))
  have hJE := ((contDiffOn_qJE J L (u z)).mono (qGood_sub J L (u z))).comp hY
    fun _ h => qGoodU_Y h
  have hj := (contDiff_qjfst z).contDiffOn (s := qGoodU J L u z)
  exact hG.clm_comp ((hD2.add ((hJE.clm_comp hD2).clm_comp hj)).const_smul _)

end Decomp

/-! ## 6. Small sections -/

section Small

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) {u : sphere3.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {A : SectionAtlas (E := E) sphere3 u}
  (hA : DiscsInCharts A)

include hu hA in
/-- **A uniform size bound on the discs**: there is `ε₀ > 0` such that for every disc `i`,
`p ∈ K = {r² ≤ 3/16}` and `‖c‖ ≤ ε₀`, `(place p, c) ∈ qGoodU J L u z_i`. -/
theorem exists_q_eps :
    ∃ ε₀ > 0, ∀ i, ∀ p ∈ KP, ∀ c : E, ‖c‖ ≤ ε₀ →
      (sphere3.place (A.center i) (A.ε i) p, c) ∈ qGoodU J L u (A.center i) := by
  have hK : ∀ i, IsCompact (qU (E := E) u (A.center i) ''
      (sphere3.place (A.center i) (A.ε i) '' KP)) :=
    fun i => (isCompact_KP.image (continuous_place (A.center i) (A.ε i))).image_of_continuousOn
      ((contDiffOn_qU hu (A.center i)).continuousOn.mono (by
        rintro _ ⟨p, hp, rfl⟩; exact place_mem_qUDom hA i hp))
  have hKt : ∀ i, qU (E := E) u (A.center i) '' (sphere3.place (A.center i) (A.ε i) '' KP) ⊆
      (extChartAt 𝓘(ℝ, E) (u (A.center i))).target := by
    rintro i _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact qU_mem_target (place_mem_qUDom hA i hp)
  choose e he h using fun i => exists_qGam_isUnit J L (u (A.center i)) (hK i) (hKt i)
  rcases isEmpty_or_nonempty (Fin A.nd) with hn | hn
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min e
    refine ⟨e i₀, he i₀, fun i p hp c hc => ⟨⟨place_mem_qUDom hA i hp, trivial⟩, ?_⟩⟩
    exact h i _ (mem_image_of_mem _ (mem_image_of_mem _ hp)) c (hc.trans (hi₀ i))

end Small

/-! ## 7. The cut-off coefficient functions -/

section Cut

/-- A cut-off in `c`: `1` for `‖c‖ ≤ ε₀/2`, `0` for `‖c‖² ≥ ε₀²/2`. -/
def qbump (ε₀ : ℝ) (c : E) : ℝ := Real.smoothTransition (2 - 4 / ε₀ ^ 2 * ‖c‖ ^ 2)

lemma contDiff_qbump (ε₀ : ℝ) : ContDiff ℝ ∞ (qbump (E := E) ε₀) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

lemma qbump_eq_one {ε₀ : ℝ} (hε₀ : 0 < ε₀) {c : E} (hc : ‖c‖ ≤ ε₀ / 2) : qbump ε₀ c = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : ‖c‖ ^ 2 ≤ (ε₀ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  have h2 : 4 / ε₀ ^ 2 * ‖c‖ ^ 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  linarith

lemma qbump_eq_zero {ε₀ : ℝ} (hε₀ : 0 < ε₀) {c : E} (hc : ε₀ ^ 2 / 2 ≤ ‖c‖ ^ 2) :
    qbump ε₀ c = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h2 : 2 ≤ 4 / ε₀ ^ 2 * ‖c‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

variable (E) in
/-- The point of the strip in a tuple `(p, c)`. -/
def qpt (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : ℝ × ℝ := (y (Sum.inl 0), y (Sum.inl 1))

/-- The vector of `E` in a tuple `(p, c)`. -/
def qcv (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : E := ncAny_vec (y ∘ Sum.inr)

lemma contDiff_qpt : ContDiff ℝ ∞ (qpt E) :=
  (contDiff_apply ℝ ℝ (Sum.inl 0)).prodMk (contDiff_apply ℝ ℝ (Sum.inl 1))

lemma contDiff_qcv : ContDiff ℝ ∞ (qcv (E := E)) :=
  contDiff_ncAny_vec.comp (contDiff_pi.2 fun l => contDiff_apply ℝ ℝ (Sum.inr l))

lemma qpt_zero : qpt E 0 = 0 := rfl

lemma qcv_elim (a : Fin 2 → ℝ) (c : Fin (Module.finrank ℝ E) → ℝ) :
    qcv (Sum.elim a c) = ncAny_vec c := rfl

lemma qpt_aPt {p : ℝ × ℝ} (hp : p ∈ closedDisc) (c : Fin (Module.finrank ℝ E) → ℝ) :
    qpt E (Sum.elim (fun m => s2aPt m p) c) = p := by
  simp only [qpt, Sum.elim_inl, s2aPt, chiP_eq_one hp, one_mul, if_true]
  rfl

end Cut

section Coef

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (u : sphere3.S → Q) (z : S2)
  (ε ε₀ : ℝ)

/-- The elementary matrix `w ↦ w_{d'} b_l`. -/
def qBm (d' : Fin 2) (l : Fin (Module.finrank ℝ E)) : E2 →L[ℝ] E :=
  (EuclideanSpace.proj d' : E2 →L[ℝ] ℝ).smulRight (Module.finBasis ℝ E l)

/-- A linear map `ℝ² → E` from its values on the unit vectors. -/
lemma q_fderiv_decomp (T : E2 →L[ℝ] E) (a : Fin 2 → Fin (Module.finrank ℝ E) → ℝ)
    (h : ∀ d', T (EuclideanSpace.single d' 1) = ∑ l, a d' l • Module.finBasis ℝ E l) :
    T = ∑ t : Fin 2 × Fin (Module.finrank ℝ E), a t.1 t.2 • qBm t.1 t.2 := by
  ext1 w
  have hw : w = ∑ d', w d' • EuclideanSpace.single d' (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_two]
  conv_lhs => rw [hw]
  rw [map_sum, _root_.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [map_smul, h d', Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [_root_.smul_apply, qBm, ContinuousLinearMap.smulRight_apply, smul_smul]
  rw [mul_comm]
  rfl

/-- The map `(p, c) ↦ (place p, c)`. -/
def qxc (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : E2 × E :=
  (sphere3.place z ε (qpt E y), qcv y)

lemma contDiff_qxc : ContDiff ℝ ∞ (qxc (E := E) z ε) :=
  ((contDiff_place (X := sphere3) z ε).comp contDiff_qpt).prodMk contDiff_qcv

/-- The cut-off `χ(p) · bump(c)`. -/
def qcut (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : ℝ :=
  chiP (qpt E y) * qbump ε₀ (qcv y)

lemma contDiff_qcut : ContDiff ℝ ∞ (qcut (E := E) ε₀) :=
  (contDiff_chiP.comp contDiff_qpt).mul ((contDiff_qbump ε₀).comp contDiff_qcv)

/-- **The coefficient of `β` in the block `(k, d)`**:
`χ(p) bump(c) e_k*(qPm (place p, c) e_d)`. -/
def qgP (k : Fin (Module.finrank ℝ E)) (d : Fin 2)
    (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : ℝ :=
  qcut ε₀ y * crd k (qPm J L u z (qxc z ε y) (EuclideanSpace.single d 1))

/-- **The coefficient of `ε⁻¹ β ∂_{d'} c_l` in the block `(k, d)`**:
`χ(p) bump(c) e_k*(qQm (place p, c) (qBm d' l) e_d)`. -/
def qgQ (k : Fin (Module.finrank ℝ E)) (d d' : Fin 2) (l : Fin (Module.finrank ℝ E))
    (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : ℝ :=
  qcut ε₀ y * crd k (qQm J L u z (qxc z ε y) (qBm d' l) (EuclideanSpace.single d 1))

lemma qgP_zero (k d) : qgP J L u z ε ε₀ k d 0 = 0 := by
  simp only [qgP, qcut, qpt_zero, chiP_zero, zero_mul]

lemma qgQ_zero (k d d' l) : qgQ J L u z ε ε₀ k d d' l 0 = 0 := by
  simp only [qgQ, qcut, qpt_zero, chiP_zero, zero_mul]

variable {J L u z ε ε₀}

/-- The support of the cut-off lies where the chart readings are defined. -/
lemma qcut_support (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ qGoodU J L u z) :
    ∃ K : Set (Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ), IsClosed K ∧
      (∀ y ∉ K, qcut ε₀ y = 0) ∧ K ⊆ qxc z ε ⁻¹' qGoodU J L u z := by
  refine ⟨qpt E ⁻¹' KP ∩ {y | ‖qcv y‖ ^ 2 ≤ ε₀ ^ 2 / 2},
    (isClosed_KP.preimage contDiff_qpt.continuous).inter
      (isClosed_le (contDiff_qcv.continuous.norm.pow 2) continuous_const), fun y hy => ?_,
    fun y hy => hW _ hy.1 _ ?_⟩
  · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, not_and_or, not_le] at hy
    rcases hy with h | h
    · rw [qcut, chiP_eq_zero h, zero_mul]
    · rw [qcut, qbump_eq_zero hε₀ h.le, mul_zero]
  · have h1 : ‖qcv y‖ ^ 2 ≤ ε₀ ^ 2 := hy.2.trans (by nlinarith)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε₀.le (by norm_num)).1 h1

variable (J L u z ε ε₀)

theorem contDiff_qgP (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ qGoodU J L u z) (k d) :
    ContDiff ℝ ∞ (qgP J L u z ε ε₀ k d) := by
  obtain ⟨K, hK, hcK, hKU⟩ := qcut_support hε₀ hW
  refine s2_contDiff_mul_of_closed (contDiff_qcut ε₀) hcK hK
    ((isOpen_qGoodU hu).preimage (contDiff_qxc z ε).continuous) hKU ?_
  exact (crdL k).contDiff.comp_contDiffOn (((contDiffOn_qPm J L u z hu).comp
    (contDiff_qxc z ε).contDiffOn fun y hy => hy).clm_apply contDiffOn_const)

theorem contDiff_qgQ (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ qGoodU J L u z)
    (k d d' l) : ContDiff ℝ ∞ (qgQ J L u z ε ε₀ k d d' l) := by
  obtain ⟨K, hK, hcK, hKU⟩ := qcut_support hε₀ hW
  refine s2_contDiff_mul_of_closed (contDiff_qcut ε₀) hcK hK
    ((isOpen_qGoodU hu).preimage (contDiff_qxc z ε).continuous) hKU ?_
  exact (crdL k).contDiff.comp_contDiffOn (((contDiffOn_qQm J L u z hu (qBm d' l)).comp
    (contDiff_qxc z ε).contDiffOn fun y hy => hy).clm_apply contDiffOn_const)

variable {J L u z ε ε₀}

lemma qcut_eq_one (hε₀ : 0 < ε₀) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ}
    (hp : qpt E y ∈ closedDisc) (hc : ‖qcv y‖ ≤ ε₀ / 2) : qcut ε₀ y = 1 := by
  rw [qcut, chiP_eq_one hp, qbump_eq_one hε₀ hc, one_mul]

lemma qgP_eq (hε₀ : 0 < ε₀) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ}
    (hp : qpt E y ∈ closedDisc) (hc : ‖qcv y‖ ≤ ε₀ / 2) (k d) :
    qgP J L u z ε ε₀ k d y = crd k (qPm J L u z (qxc z ε y) (EuclideanSpace.single d 1)) := by
  rw [qgP, qcut_eq_one hε₀ hp hc, one_mul]

lemma qgQ_eq (hε₀ : 0 < ε₀) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ}
    (hp : qpt E y ∈ closedDisc) (hc : ‖qcv y‖ ≤ ε₀ / 2) (k d d' l) :
    qgQ J L u z ε ε₀ k d d' l y =
      crd k (qQm J L u z (qxc z ε y) (qBm d' l) (EuclideanSpace.single d 1)) := by
  rw [qgQ, qcut_eq_one hε₀ hp hc, one_mul]

end Coef

end S2Q

end GWMemoir
