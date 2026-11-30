import GWMemoir.S2BlkCoef

/-!
# The section `f_u` at a smooth centre `u : S² → S²`, read in two charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and §3.1
(p. 66), on `sphere3`, `Q = S²` with the radial local addition `ex` and an almost complex
structure `J` of `S²`, at a smooth centre `u : S² → S²`.  In the disc `i` with centre `z`, the
point `q = ψ_z⁻¹ x` of the surface is read in the chart `ψ_z` at `z`, the value `u(q)` and the
section `η(q) ∈ T_{u(q)} S²` in the chart `ψ_w` at `w = u(z)` (the disc coordinates `cU` of the
section atlas).  Write `U = ψ_w ∘ u ∘ ψ_z⁻¹` (`s2U`) and `c̃(x) = Γ_{u(q) → w} η(q)` (`s2C`).

* `s2U`, `s2UDom`, `contDiffOn_s2U`: `U` is smooth on the open set where `u(q)` lies in the
  chart at `w`;
* **`s2_mfderiv_of_chart2`**: derivatives of maps of `S²` read in two charts;
* **`s2_formAt_eq`**: where `(U x, c̃ x) ∈ s2Dom w`, `f_u(η)` read in the two charts at `q` is
  `s2Gam (U x, c̃ x)⁻¹ ∘ ½ (DW + J̃(W x) ∘ DW ∘ j̃(x))`, `W = s2E w (U, c̃)`,
  `DW = D₁ s2E (U x, c̃ x) ∘ DU(x) + D₂ s2E (U x, c̃ x) ∘ Dc̃(x)`, `J̃ = s2J J w`,
  `j̃ = s2J jStd z`;
* **`s2_formDiscRep_eq`**: the disc representative of `f_u(η)`;
* `s2Pm`, `s2Qm`, **`s2_form_decomp`**: the form is affine in `Dc̃(x)`; both parts are smooth on
  the open set `s2Good J u z` (`contDiffOn_s2Pm`, `contDiffOn_s2Qm`);
* **`exists_s2_eps`**, **`s2Fu_isAntiOff_small`**: a uniform size on the discs, and `f_u(η)`
  lies in the fibre at `u` for small `η`;
* `s2gP`, `s2gQ`, **`contDiff_s2gP`**, **`contDiff_s2gQ`**: the cut-off coefficients, smooth
  functions of `(p, c)` vanishing at `0`, as asked by `NcAny.compHVP`.

At `u = id` this is `GWMemoir.s2_formAt_eq`, `GWMemoir.s2_formDiscRep_eq` and the coefficients
of `GWMemoir.S2BlkCoef`, with `U = id`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

/-! ## 1. The centre read in two charts -/

section Map

variable (u : sphere3.S → S2)

/-- `u` read from the chart at `z` to the chart at `u z`: `U = ψ_{u z} ∘ u ∘ ψ_z⁻¹`. -/
def s2U (z : S2) (x : E2) : E2 :=
  extChartAt 𝓘(ℝ, E2) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x))

/-- The open set where `u` maps into the chart at `u z`. -/
def s2UDom (z : S2) : Set E2 :=
  {x | u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source}

/-- The derivative `DU(x)`. -/
def s2DU (z : S2) (x : E2) : E2 →L[ℝ] E2 := fderiv ℝ (s2U u z) x

/-- The point `(U x, c)` at which the chart functions of the target are evaluated. -/
def s2Y (z : S2) (xc : E2 × E2) : E2 × E2 := (s2U u z xc.1, xc.2)

variable {u}

lemma isOpen_s2UDom (hu : Continuous u) (z : S2) : IsOpen (s2UDom u z) :=
  (isOpen_extChartAt_source (u z)).preimage (hu.comp (contMDiff_s2_symm z).continuous)

lemma contDiffOn_s2U (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (z : S2) :
    ContDiffOn ℝ ∞ (s2U u z) (s2UDom u z) := by
  have h := (contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞) (x := u z)).comp
    (hu.comp (contMDiff_s2_symm z)).contMDiffOn (s := s2UDom u z) fun x hx => by
      rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hx
  exact contMDiffOn_iff_contDiffOn.1 h

lemma contDiffOn_s2DU (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (z : S2) :
    ContDiffOn ℝ ∞ (s2DU u z) (s2UDom u z) :=
  (contDiffOn_s2U hu z).fderiv_of_isOpen (isOpen_s2UDom hu.continuous z) (by simp)

lemma differentiableAt_s2U (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {z : S2} {x : E2}
    (hx : x ∈ s2UDom u z) : DifferentiableAt ℝ (s2U u z) x :=
  ((contDiffOn_s2U hu z).contDiffAt ((isOpen_s2UDom hu.continuous z).mem_nhds hx)).differentiableAt
    (by simp)

lemma s2U_symm {z : S2} {x : E2} (hx : x ∈ s2UDom u z) :
    (extChartAt 𝓘(ℝ, E2) (u z)).symm (s2U u z x) = u ((extChartAt 𝓘(ℝ, E2) z).symm x) :=
  (extChartAt 𝓘(ℝ, E2) (u z)).left_inv hx

lemma contDiffOn_s2Y (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (z : S2) :
    ContDiffOn ℝ ∞ (s2Y u z) (s2UDom u z ×ˢ univ) :=
  ((contDiffOn_s2U hu z).comp contDiff_fst.contDiffOn fun _ h => h.1).prodMk
    contDiff_snd.contDiffOn

/-- On the closed set `KP` of a disc, the point lies in `s2UDom` (`DiscsInCharts`). -/
lemma place_mem_s2UDom {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A)
    (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ KP) :
    sphere3.place (A.center i) (A.ε i) p ∈ s2UDom u (A.center i) :=
  hA i p hp

end Map

/-! ## 2. Derivatives read in two charts -/

section Chart

/-- **Reading a derivative in two charts**: if `f(ψ_z⁻¹ x') = ψ_w⁻¹(F x')` near `x` with `F`
differentiable at `x`, then `f` is differentiable at `q = ψ_z⁻¹ x` and
`Γ_{f(q) → w} ∘ Tf(q) ∘ Γ_{z → q} = DF(x)`. -/
theorem s2_mfderiv_of_chart2 (z w : S2) {f : S2 → S2} {F : E2 → E2} {x : E2}
    (hF : DifferentiableAt ℝ F x)
    (hE : ∀ᶠ x' in 𝓝 x, f ((extChartAt 𝓘(ℝ, E2) z).symm x') =
      (extChartAt 𝓘(ℝ, E2) w).symm (F x')) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f ((extChartAt 𝓘(ℝ, E2) z).symm x) ∧
      (tangentCoordChange 𝓘(ℝ, E2) (f ((extChartAt 𝓘(ℝ, E2) z).symm x)) w
          (f ((extChartAt 𝓘(ℝ, E2) z).symm x))).comp
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f ((extChartAt 𝓘(ℝ, E2) z).symm x)).comp
          (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
            ((extChartAt 𝓘(ℝ, E2) z).symm x))) = fderiv ℝ F x := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set ψ' := extChartAt 𝓘(ℝ, E2) w
  set q := ψ.symm x
  have hq : q ∈ ψ.source := s2_symm_mem_source z x
  have hψq : ψ q = x := ψ.right_inv (s2_mem_target z x)
  have hfq : f q = ψ'.symm (F x) := hE.self_of_nhds
  have hfe : f =ᶠ[𝓝 q] (ψ'.symm ∘ F ∘ ψ) := by
    have h1 : ∀ᶠ y in 𝓝 q, f (ψ.symm (ψ y)) = ψ'.symm (F (ψ y)) :=
      (continuousAt_extChartAt' hq).eventually (by rw [hψq]; exact hE)
    filter_upwards [h1, (isOpen_extChartAt_source z).mem_nhds hq] with y h1 h2
    rw [ψ.left_inv h2] at h1
    exact h1
  have hc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ q := s2_mdifferentiableAt_chart z q hq
  have hF' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F (ψ q) := by
    rw [hψq]; exact hF.mdifferentiableAt
  have hFc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (F ∘ ψ) q := hF'.comp q hc
  have hs : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ'.symm ((F ∘ ψ) q) :=
    s2_mdifferentiableAt_symm w _
  refine ⟨(hs.comp q hFc).congr_of_eventuallyEq hfe, ?_⟩
  rw [hfe.mfderiv_eq, mfderiv_comp q hs hFc, mfderiv_comp q hF' hc, mfderiv_eq_fderiv,
    Function.comp_apply]
  rw [s2_mfderiv_symm, s2_mfderiv_chart z q hq, hψq, ← hfq]
  refine ContinuousLinearMap.ext fun v => ?_
  change tangentCoordChange 𝓘(ℝ, E2) (f q) w (f q) (tangentCoordChange 𝓘(ℝ, E2) w (f q) (f q)
    (fderiv ℝ F x (tangentCoordChange 𝓘(ℝ, E2) q z q (tangentCoordChange 𝓘(ℝ, E2) z q q v)))) = _
  rw [s2_tcc_inv' w _ (by rw [hfq]; exact s2_symm_mem_source w _), s2_tcc_inv' z q hq]

/-- The algebra behind `s2_formAt_eq`, with different trivializations on the two sides. -/
lemma s2_form_alg2 (Av Td Ad B B' Γ G L Je jq : E2 →L[ℝ] E2) (hTA : ∀ w, Td (Ad w) = w)
    (hB : ∀ w, B' (B w) = w) (hinv : Ring.inverse G = Av ∘L Ring.inverse Γ ∘L B') :
    Av ∘L (Ring.inverse Γ ∘L ((1 / 2 : ℝ) • (L + Je ∘L L ∘L jq))) ∘L Td =
      Ring.inverse G ∘L ((1 / 2 : ℝ) • (B ∘L L ∘L Td +
        (B ∘L Je ∘L B') ∘L (B ∘L L ∘L Td) ∘L (Ad ∘L jq ∘L Td))) := by
  rw [hinv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
    map_smul, map_add, hB, hTA]

/-- Moving the base point of `ex` along an equation. -/
lemma s2_ex_base (w : S2) {a b : S2} (h : a = b) (c : E2) :
    ncM_ex ⟨a, tangentCoordChange 𝓘(ℝ, E2) w a a c⟩ =
      ncM_ex ⟨b, tangentCoordChange 𝓘(ℝ, E2) w b b c⟩ := by
  subst h; rfl

/-- Moving the base point of the transport along an equation. -/
lemma s2_transport_base (J : AlmostComplexStructure E2 S2) (w : S2) {a b : S2} (h : a = b)
    (c : E2) :
    (ncM_localAddition.transport J a (tangentCoordChange 𝓘(ℝ, E2) w a a c)).comp
        (tangentCoordChange 𝓘(ℝ, E2) w a a) =
      (ncM_localAddition.transport J b (tangentCoordChange 𝓘(ℝ, E2) w b b c)).comp
        (tangentCoordChange 𝓘(ℝ, E2) w b b) := by
  subst h; rfl

lemma s2_isUnit_transport_base (J : AlmostComplexStructure E2 S2) (w : S2) {a b : S2}
    (h : a = b) (c : E2)
    (hu : IsUnit (ncM_localAddition.transport J a (tangentCoordChange 𝓘(ℝ, E2) w a a c))) :
    IsUnit (ncM_localAddition.transport J b (tangentCoordChange 𝓘(ℝ, E2) w b b c)) := by
  subst h; exact hu

/-- If the transport read in the chart at `w` is invertible at `(X, c)`, so is the transport
at `ψ_w⁻¹ X`, at the vector `Γ_{w → ψ_w⁻¹ X} c`. -/
theorem isUnit_transport_of_s2Gam' (J : AlmostComplexStructure E2 S2) (w : S2) {X c : E2}
    (hdom : (X, c) ∈ s2Dom w) (h : IsUnit (s2Gam J w (X, c))) :
    IsUnit (ncM_localAddition.transport J ((extChartAt 𝓘(ℝ, E2) w).symm X)
      (tangentCoordChange 𝓘(ℝ, E2) w ((extChartAt 𝓘(ℝ, E2) w).symm X)
        ((extChartAt 𝓘(ℝ, E2) w).symm X) c)) := by
  set q := (extChartAt 𝓘(ℝ, E2) w).symm X
  have hq : q ∈ (extChartAt 𝓘(ℝ, E2) w).source := s2_symm_mem_source w X
  have hes : s2Ex w (X, c) ∈ (extChartAt 𝓘(ℝ, E2) w).source := hdom
  set UB := s2TccUnit w (s2Ex w (X, c)) hes
  set UT := s2TccUnit w q hq
  set Γ := ncM_localAddition.transport J q (tangentCoordChange 𝓘(ℝ, E2) w q q c)
  have hG : s2Gam J w (X, c) = (UB : E2 →L[ℝ] E2) * Γ * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) := by
    rw [s2Gam_eq J w hdom]
    rfl
  have e : Γ = ↑UB⁻¹ * s2Gam J w (X, c) * (UT : E2 →L[ℝ] E2) := by
    rw [hG, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.inv_mul,
      mul_one]
  rw [e]
  exact (UB⁻¹.isUnit.mul h).mul UT.isUnit

end Chart

/-! ## 3. The section in the two charts -/

section Form

variable (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2)

/-- The section `η` read in the chart at `u z`: `c̃(x) = Γ_{u(q) → u(z)} η(q)`, `q = ψ_z⁻¹ x`. -/
def s2C (z : S2) (η : Section E2 sphere3) (x : E2) : E2 :=
  tangentCoordChange 𝓘(ℝ, E2) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (u z)
    (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (η ((extChartAt 𝓘(ℝ, E2) z).symm x))

/-- The local addition along `η`, read in the two charts: `W(x) = s2E w (U x, c̃ x)`. -/
def s2W (z : S2) (η : Section E2 sphere3) (x : E2) : E2 :=
  s2E (u z) (s2U u z x, s2C u z η x)

variable {u}

lemma s2C_tcc {z : S2} (η : Section E2 sphere3) {x : E2} (hx : x ∈ s2UDom u z) :
    tangentCoordChange 𝓘(ℝ, E2) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x))
      (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (s2C u z η x) =
        η ((extChartAt 𝓘(ℝ, E2) z).symm x) :=
  s2_tcc_inv (u z) _ hx _

lemma s2Ex_s2C {z : S2} (η : Section E2 sphere3) {x : E2} (hx : x ∈ s2UDom u z) :
    s2Ex (u z) (s2U u z x, s2C u z η x) =
      ncM_localAddition.ex ⟨u ((extChartAt 𝓘(ℝ, E2) z).symm x),
        η ((extChartAt 𝓘(ℝ, E2) z).symm x)⟩ := by
  rw [s2Ex_eq]
  dsimp only
  rw [s2_ex_base (u z) (s2U_symm hx)]
  exact congrArg (fun v => ncM_ex ⟨u ((extChartAt 𝓘(ℝ, E2) z).symm x), v⟩) (s2C_tcc η hx)

/-- The derivative `DW(x) = D₁ s2E (U x, c̃ x) ∘ DU(x) + D₂ s2E (U x, c̃ x) ∘ Dc̃(x)`. -/
lemma fderiv_s2W {z : S2} (η : Section E2 sphere3) {x : E2}
    (hdom : (s2U u z x, s2C u z η x) ∈ s2Dom (u z)) (hdU : DifferentiableAt ℝ (s2U u z) x)
    (hd : DifferentiableAt ℝ (s2C u z η) x) :
    DifferentiableAt ℝ (s2W u z η) x ∧ fderiv ℝ (s2W u z η) x =
      (s2D1 (u z) (s2U u z x, s2C u z η x)).comp (fderiv ℝ (s2U u z) x) +
        (s2D2 (u z) (s2U u z x, s2C u z η x)).comp (fderiv ℝ (s2C u z η) x) := by
  have hp : HasFDerivAt (fun x' => (s2U u z x', s2C u z η x'))
      ((fderiv ℝ (s2U u z) x).prod (fderiv ℝ (s2C u z η) x)) x :=
    hdU.hasFDerivAt.prodMk hd.hasFDerivAt
  have hE := (differentiableAt_s2E (u z) hdom).hasFDerivAt
  have h := hE.comp x hp
  refine ⟨h.differentiableAt, ?_⟩
  rw [show s2W u z η = s2E (u z) ∘ fun x' => (s2U u z x', s2C u z η x') from rfl, h.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    _root_.add_apply, s2D1, s2D2, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Near `x`, the local addition along `η` is `ψ_w⁻¹ ∘ W ∘ ψ_z`. -/
lemma s2W_eventually (hu : Continuous u) {z : S2} (η : Section E2 sphere3) {x : E2}
    (hU : x ∈ s2UDom u z) (hdom : (s2U u z x, s2C u z η x) ∈ s2Dom (u z))
    (hcU : ContinuousAt (s2U u z) x) (hc : ContinuousAt (s2C u z η) x) :
    ∀ᶠ x' in 𝓝 x, ncM_localAddition.ex ⟨u ((extChartAt 𝓘(ℝ, E2) z).symm x'),
      η ((extChartAt 𝓘(ℝ, E2) z).symm x')⟩ =
        (extChartAt 𝓘(ℝ, E2) (u z)).symm (s2W u z η x') := by
  have h1 : ∀ᶠ x' in 𝓝 x, (s2U u z x', s2C u z η x') ∈ s2Dom (u z) :=
    (hcU.prodMk hc).preimage_mem_nhds ((isOpen_s2Dom (u z)).mem_nhds hdom)
  filter_upwards [h1, (isOpen_s2UDom hu z).mem_nhds hU] with x' hx' hU'
  rw [s2W, s2E_symm (u z) hx', s2Ex_s2C η hU']

variable (u)

/-- **The section `f_u(η)` read in the two charts**: where `x ∈ s2UDom`, `(U x, c̃ x) ∈ s2Dom w`
and `U`, `c̃` are differentiable at `x`, `f_u(η)` at `q = ψ_z⁻¹ x` read from the chart at `z` to
the chart at `w = u z` is `s2Gam (U x, c̃ x)⁻¹ ∘ ½ (D + J̃(W x) ∘ D ∘ j̃(x))`, `D = DW(x)`. -/
theorem s2_formAt_eq (hu : Continuous u) (z : S2) (η : Section E2 sphere3) {x : E2}
    (hU : x ∈ s2UDom u z) (hdom : (s2U u z x, s2C u z η x) ∈ s2Dom (u z))
    (hdU : DifferentiableAt ℝ (s2U u z) x) (hd : DifferentiableAt ℝ (s2C u z η) x) :
    formAt u z (s2Fu J u η) ((extChartAt 𝓘(ℝ, E2) z).symm x) =
      Ring.inverse (s2Gam J (u z) (s2U u z x, s2C u z η x)) ∘L ((1 / 2 : ℝ) •
        (fderiv ℝ (s2W u z η) x + (s2J J (u z) (s2W u z η x)) ∘L (fderiv ℝ (s2W u z η) x) ∘L
          s2J jStd z x)) := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set w := u z
  set q := ψ.symm x
  set g : S2 → S2 := fun y => ncM_localAddition.ex ⟨u y, η y⟩
  have hq : q ∈ ψ.source := s2_symm_mem_source z x
  have huq : u q ∈ (extChartAt 𝓘(ℝ, E2) w).source := hU
  have he : s2Ex w (s2U u z x, s2C u z η x) = g q := s2Ex_s2C η hU
  have hes : g q ∈ (extChartAt 𝓘(ℝ, E2) w).source := by rw [← he]; exact hdom
  obtain ⟨-, hD⟩ := s2_mfderiv_of_chart2 z w (f := g) (fderiv_s2W η hdom hdU hd).1
    (s2W_eventually hu η hU hdom hdU.continuousAt hd.continuousAt)
  have hUq : (extChartAt 𝓘(ℝ, E2) w).symm (s2U u z x) = u q := s2U_symm hU
  -- the transport in the chart
  have hG : s2Gam J w (s2U u z x, s2C u z η x) = (s2TccUnit w (g q) hes : E2 →L[ℝ] E2) *
      ncM_localAddition.transport J (u q) (η q) *
        ((s2TccUnit w (u q) huq)⁻¹ : (E2 →L[ℝ] E2)ˣ) := by
    rw [s2Gam_eq J w hdom]
    change _ = (tangentCoordChange 𝓘(ℝ, E2) (g q) w (g q)).comp
      ((ncM_localAddition.transport J (u q) (η q)).comp (tangentCoordChange 𝓘(ℝ, E2) w (u q)
        (u q)))
    dsimp only
    rw [s2_transport_base J w hUq, he, s2C_tcc η hU]
  have hinv : Ring.inverse (s2Gam J w (s2U u z x, s2C u z η x)) =
      (tangentCoordChange 𝓘(ℝ, E2) (u q) w (u q)).comp
        ((Ring.inverse (ncM_localAddition.transport J (u q) (η q))).comp
          (tangentCoordChange 𝓘(ℝ, E2) w (g q) (g q))) := by
    rw [hG, s2_inverse_conj, inv_inv]
    rfl
  -- the complex structures in the charts
  have hJe : s2J J w (s2W u z η x) = (tangentCoordChange 𝓘(ℝ, E2) (g q) w (g q)).comp
      ((J.J (g q)).comp (tangentCoordChange 𝓘(ℝ, E2) w (g q) (g q))) := by
    rw [s2J, s2W, s2E_symm w hdom, he]; rfl
  have hjq : s2J jStd z x = (tangentCoordChange 𝓘(ℝ, E2) q z q).comp
      ((jStd.J q).comp (tangentCoordChange 𝓘(ℝ, E2) z q q)) := rfl
  rw [hjq, hJe, ← hD]
  exact s2_form_alg2 (tangentCoordChange 𝓘(ℝ, E2) (u q) w (u q))
    (tangentCoordChange 𝓘(ℝ, E2) z q q) (tangentCoordChange 𝓘(ℝ, E2) q z q)
    (tangentCoordChange 𝓘(ℝ, E2) (g q) w (g q)) (tangentCoordChange 𝓘(ℝ, E2) w (g q) (g q))
    (ncM_localAddition.transport J (u q) (η q)) (s2Gam J w (s2U u z x, s2C u z η x))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g q) (J.J (g q)) (jStd.J q) (s2_tcc_inv z q hq)
    (s2_tcc_inv w (g q) hes) hinv

end Form

/-! ## 4. In the disc coordinates -/

section Disc

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (A : SectionAtlas (E := E2) sphere3 u)

lemma cU_eq_s2C (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (η : Section E2 sphere3)
    (p : ℝ × ℝ) :
    cU A i k η p = crd k (s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) := rfl

/-- `c̃` is rebuilt from the disc coordinates: `c̃(x) = ∑_k c_{i,k}(placeInv x) b_k`. -/
lemma s2C_eq_sum (i : Fin A.nd) (η : Section E2 sphere3) (hε : A.ε i ≠ 0) (x : E2) :
    s2C u (A.center i) η x =
      ∑ k, cU A i k η (placeInv (X := sphere3) (A.center i) (A.ε i) x) •
        Module.finBasis ℝ E2 k := by
  simp only [cU_eq_s2C, place_placeInv _ hε]
  conv_lhs => rw [← (Module.finBasis ℝ E2).sum_repr (s2C u (A.center i) η x)]
  rfl

/-- **The derivative of `c̃` from the disc coordinates.** -/
theorem s2C_hasFDerivAt (i : Fin A.nd) (η : Section E2 sphere3) (hε : A.ε i ≠ 0)
    {p : ℝ × ℝ} (hd : ∀ k, DifferentiableAt ℝ (cU A i k η) p) :
    DifferentiableAt ℝ (s2C u (A.center i) η) (sphere3.place (A.center i) (A.ε i) p) ∧
      ∀ d : Fin 2, fderiv ℝ (s2C u (A.center i) η) (sphere3.place (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1) =
          (A.ε i)⁻¹ • ∑ k, fderiv ℝ (cU A i k η) p (dir2 d) • Module.finBasis ℝ E2 k := by
  set z := A.center i
  set ε := A.ε i
  set x := sphere3.place z ε p
  set g : ℝ × ℝ → E2 := fun p' => ∑ k, cU A i k η p' • Module.finBasis ℝ E2 k
  have hpx : placeInv (X := sphere3) z ε x = p := placeInv_place z hε p
  have hgd : DifferentiableAt ℝ g p :=
    DifferentiableAt.fun_sum fun k _ => (hd k).smul_const _
  have he : s2C u z η = g ∘ placeInv (X := sphere3) z ε := funext (s2C_eq_sum A i η hε)
  have hpi : DifferentiableAt ℝ (placeInv (X := sphere3) z ε) x :=
    (contDiff_placeInv (X := sphere3) z ε).differentiable (by simp) x
  have hdiff : DifferentiableAt ℝ (s2C u z η) x := by
    rw [he]; exact (hpx ▸ hgd).comp x hpi
  refine ⟨hdiff, fun d => ?_⟩
  have hcp : s2C u z η ∘ sphere3.place z ε = g := by
    funext p'; simp only [Function.comp_apply, he, placeInv_place z hε p']
  have h1 : fderiv ℝ (s2C u z η ∘ sphere3.place z ε) p (dir2 d) =
      ε • fderiv ℝ (s2C u z η) x (EuclideanSpace.single d 1) := by
    rw [fderiv_comp p hdiff (hasFDerivAt_place z ε p).differentiableAt,
      ContinuousLinearMap.comp_apply, fderiv_place_dir, map_smul]
  have h2 : fderiv ℝ g p (dir2 d) = ∑ k, fderiv ℝ (cU A i k η) p (dir2 d) •
      Module.finBasis ℝ E2 k := by
    have : HasFDerivAt g (∑ k, (fderiv ℝ (cU A i k η) p).smulRight (Module.finBasis ℝ E2 k)) p :=
      HasFDerivAt.fun_sum fun k _ => (hd k).hasFDerivAt.smul_const _
    rw [this.fderiv, _root_.sum_apply]
    rfl
  rw [hcp, h2] at h1
  rw [h1, smul_smul, inv_mul_cancel₀ hε, one_smul]

/-- **The disc representative of `f_u(η)` at a smooth centre `u`.** -/
theorem s2_formDiscRep_eq (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) (η : Section E2 sphere3) (hε : A.ε i ≠ 0) {p : ℝ × ℝ}
    (hU : sphere3.place (A.center i) (A.ε i) p ∈ s2UDom u (A.center i))
    (hdom : (s2U u (A.center i) (sphere3.place (A.center i) (A.ε i) p),
      s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) ∈ s2Dom (u (A.center i)))
    (hd : ∀ k, DifferentiableAt ℝ (cU A i k η) p) :
    formDiscRep A i d k (s2Fu J u η) p = discCut p * crd k
      ((Ring.inverse (s2Gam J (u (A.center i))
          (s2U u (A.center i) (sphere3.place (A.center i) (A.ε i) p),
            s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p))) ∘L
        ((1 / 2 : ℝ) •
          (fderiv ℝ (s2W u (A.center i) η) (sphere3.place (A.center i) (A.ε i) p) +
          (s2J J (u (A.center i)) (s2W u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)))
            ∘L (fderiv ℝ (s2W u (A.center i) η) (sphere3.place (A.center i) (A.ε i) p)) ∘L
              s2J jStd (A.center i) (sphere3.place (A.center i) (A.ε i) p))))
        (EuclideanSpace.single d 1)) := by
  have h := s2_formAt_eq J u hu.continuous (A.center i) η hU hdom (differentiableAt_s2U hu hU)
    (s2C_hasFDerivAt A i η hε hd).1
  simp only [formDiscRep]
  rw [← h]
  rfl

end Disc

/-! ## 5. The decomposition of the form in the two charts -/

section Decomp

variable (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2) (z : S2)

/-- The part of the form that does not involve `Dc̃`:
`Γ̃⁻¹ ½ (D₁ DU + J̃(E) D₁ DU j̃)` at `(U x, c)`. -/
def s2Pm (xc : E2 × E2) : E2 →L[ℝ] E2 :=
  Ring.inverse (s2Gam J (u z) (s2Y u z xc)) ∘L ((1 / 2 : ℝ) •
    ((s2D1 (u z) (s2Y u z xc)).comp (s2DU u z xc.1) +
      (s2J J (u z) (s2E (u z) (s2Y u z xc))) ∘L ((s2D1 (u z) (s2Y u z xc)).comp
        (s2DU u z xc.1)) ∘L s2J jStd z xc.1))

/-- The part of the form that is linear in `L = Dc̃`: `Γ̃⁻¹ ½ (D₂ L + J̃(E) D₂ L j̃)` at
`(U x, c)`. -/
def s2Qm (xc : E2 × E2) (L : E2 →L[ℝ] E2) : E2 →L[ℝ] E2 :=
  Ring.inverse (s2Gam J (u z) (s2Y u z xc)) ∘L ((1 / 2 : ℝ) •
    ((s2D2 (u z) (s2Y u z xc)).comp L +
      (s2J J (u z) (s2E (u z) (s2Y u z xc))) ∘L ((s2D2 (u z) (s2Y u z xc)).comp L) ∘L
        s2J jStd z xc.1))

lemma s2Qm_add (xc : E2 × E2) (L L' : E2 →L[ℝ] E2) :
    s2Qm J u z xc (L + L') = s2Qm J u z xc L + s2Qm J u z xc L' := by
  ext1 v
  simp only [s2Qm, ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, smul_add, map_smul]
  abel

lemma s2Qm_smul (xc : E2 × E2) (a : ℝ) (L : E2 →L[ℝ] E2) :
    s2Qm J u z xc (a • L) = a • s2Qm J u z xc L := by
  ext1 v
  simp only [s2Qm, ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, map_add, smul_add, map_smul]
  rw [smul_comm a (1 / 2 : ℝ), smul_comm a (1 / 2 : ℝ)]

lemma s2Qm_sum {κ : Type} (s : Finset κ) (xc : E2 × E2) (a : κ → ℝ)
    (L : κ → E2 →L[ℝ] E2) :
    s2Qm J u z xc (∑ t ∈ s, a t • L t) = ∑ t ∈ s, a t • s2Qm J u z xc (L t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := s2Qm_smul J u z xc 0 0
    rwa [zero_smul, zero_smul] at h
  | insert a' s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, s2Qm_add, s2Qm_smul, ih]

/-- **The form in the two charts is affine in `Dc̃`.** -/
theorem s2_form_decomp (x c : E2) (L : E2 →L[ℝ] E2) :
    Ring.inverse (s2Gam J (u z) (s2U u z x, c)) ∘L ((1 / 2 : ℝ) •
      (((s2D1 (u z) (s2U u z x, c)).comp (s2DU u z x) + (s2D2 (u z) (s2U u z x, c)).comp L) +
        (s2J J (u z) (s2E (u z) (s2U u z x, c))) ∘L
          ((s2D1 (u z) (s2U u z x, c)).comp (s2DU u z x) + (s2D2 (u z) (s2U u z x, c)).comp L)
            ∘L s2J jStd z x)) =
      s2Pm J u z (x, c) + s2Qm J u z (x, c) L := by
  ext1 v
  simp only [s2Pm, s2Qm, s2Y, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    _root_.add_apply, map_add, smul_add]
  abel

/-- The open set where `u` maps into the chart, the local addition stays in the chart and the
transport is invertible. -/
def s2Good : Set (E2 × E2) := (s2UDom u z ×ˢ univ) ∩ s2Y u z ⁻¹' GWMemoir.s2Good J (u z)

variable {J u z}

lemma isOpen_s2Good (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) : IsOpen (s2Good J u z) :=
  (contDiffOn_s2Y hu z).continuousOn.isOpen_inter_preimage
    ((isOpen_s2UDom hu.continuous z).prod isOpen_univ) GWMemoir.isOpen_s2Good

lemma s2Good_fst {xc : E2 × E2} (h : xc ∈ s2Good J u z) : xc.1 ∈ s2UDom u z := h.1.1

lemma s2Good_Y {xc : E2 × E2} (h : xc ∈ s2Good J u z) :
    s2Y u z xc ∈ GWMemoir.s2Good J (u z) := h.2

variable (J u z)

theorem contDiffOn_s2Pm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) :
    ContDiffOn ℝ ∞ (s2Pm J u z) (s2Good J u z) := by
  have hY := (contDiffOn_s2Y hu z).mono fun _ h => (h : _ ∈ s2Good J u z).1
  have hG := (contDiffOn_s2GamInv J (u z)).comp hY fun _ h => s2Good_Y h
  have hD1 := ((contDiffOn_s2D1 (u z)).mono (s2Good_sub J (u z))).comp hY fun _ h => s2Good_Y h
  have hJE := ((contDiffOn_s2JE J (u z)).mono (s2Good_sub J (u z))).comp hY
    fun _ h => s2Good_Y h
  have hDU := (contDiffOn_s2DU hu z).comp contDiff_fst.contDiffOn
    (s := s2Good J u z) fun _ h => s2Good_fst h
  have hj := (contDiff_s2jfst z).contDiffOn (s := s2Good J u z)
  exact hG.clm_comp (((hD1.clm_comp hDU).add ((hJE.clm_comp (hD1.clm_comp hDU)).clm_comp
    hj)).const_smul _)

theorem contDiffOn_s2Qm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (L : E2 →L[ℝ] E2) :
    ContDiffOn ℝ ∞ (fun xc => s2Qm J u z xc L) (s2Good J u z) := by
  have hY := (contDiffOn_s2Y hu z).mono fun _ h => (h : _ ∈ s2Good J u z).1
  have hG := (contDiffOn_s2GamInv J (u z)).comp hY fun _ h => s2Good_Y h
  have hD2 := (((contDiffOn_s2D2 (u z)).mono (s2Good_sub J (u z))).comp hY
    fun _ h => s2Good_Y h).clm_comp (contDiffOn_const (c := L))
  have hJE := ((contDiffOn_s2JE J (u z)).mono (s2Good_sub J (u z))).comp hY
    fun _ h => s2Good_Y h
  have hj := (contDiff_s2jfst z).contDiffOn (s := s2Good J u z)
  exact hG.clm_comp ((hD2.add ((hJE.clm_comp hD2).clm_comp hj)).const_smul _)

end Decomp

/-! ## 6. Small sections -/

section Small

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) sphere3 u}
  (hA : DiscsInCharts A)

include hu hA in
/-- **A uniform size bound on the discs**: there is `ε₀ > 0` such that for every disc `i`,
`p ∈ K = {r² ≤ 3/16}` and `‖c‖ ≤ ε₀`, `(place p, c) ∈ s2Good J u z_i`. -/
theorem exists_s2_eps :
    ∃ ε₀ > 0, ∀ i, ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ →
      (sphere3.place (A.center i) (A.ε i) p, c) ∈ s2Good J u (A.center i) := by
  have hK : ∀ i, IsCompact (s2U u (A.center i) '' (sphere3.place (A.center i) (A.ε i) '' KP)) :=
    fun i => (isCompact_KP.image (continuous_place (A.center i) (A.ε i))).image_of_continuousOn
      ((contDiffOn_s2U hu (A.center i)).continuousOn.mono (by
        rintro _ ⟨p, hp, rfl⟩; exact place_mem_s2UDom hA i hp))
  choose e he h using fun i => exists_s2Gam_isUnit J (u (A.center i)) (hK i)
  rcases isEmpty_or_nonempty (Fin A.nd) with hn | hn
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min e
    refine ⟨e i₀, he i₀, fun i p hp c hc => ⟨⟨place_mem_s2UDom hA i hp, trivial⟩, ?_⟩⟩
    exact h i _ (mem_image_of_mem _ (mem_image_of_mem _ hp)) c (hc.trans (hi₀ i))

include hu hA in
/-- **`f_u(η)` is anti-linear for small `η`**: with `ε₀` from `exists_s2_eps`, if
`‖c̃_i(place p)‖ ≤ ε₀` on every disc `i` and `p ∈ K`, then `f_u(η)` lies pointwise in the fibre at
`u`. -/
theorem s2Fu_isAntiOff_small :
    ∃ ε₀ > 0, ∀ η : Section E2 sphere3,
      (∀ i, ∀ p ∈ KP, ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ ε₀) →
      IsAntiOff J sphere3 u (s2Fu J u η) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_s2_eps J hu hA
  refine ⟨ε₀, hε₀, fun η hη => s2Fu_isAntiOff J u η fun y => ?_⟩
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · have hpK : p ∈ KP := discD_sub_KP (mem_discD_of_core hp)
    have hg := h i p hpK _ (hη i p hpK)
    have hU := s2Good_fst hg
    have hY := s2Good_Y hg
    have h1 := isUnit_transport_of_s2Gam' J (u (A.center i)) hY.1 hY.2
    have h2 := s2_isUnit_transport_base J (u (A.center i)) (s2U_symm hU) _ h1
    rw [s2C_tcc η hU] at h2
    exact h2
  · have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
    exact isEmptyElim j

end Small

/-! ## 7. The cut-off coefficient functions -/

section Coef

variable (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2) (z : S2) (ε ε₀ : ℝ)

/-- **The coefficient of `β` in the block `(k, d)`**:
`χ(p) bump(c) e_k*(s2Pm (place p, c) e_d)`. -/
def s2gP (k : Fin (Module.finrank ℝ E2)) (d : Fin 2)
    (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  s2cut ε₀ y * crd k (s2Pm J u z (s2xc z ε y) (EuclideanSpace.single d 1))

/-- **The coefficient of `ε⁻¹ β ∂_{d'} c_l` in the block `(k, d)`**:
`χ(p) bump(c) e_k*(s2Qm (place p, c) (s2Bm d' l) e_d)`. -/
def s2gQ (k : Fin (Module.finrank ℝ E2)) (d d' : Fin 2) (l : Fin (Module.finrank ℝ E2))
    (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  s2cut ε₀ y * crd k (s2Qm J u z (s2xc z ε y) (s2Bm d' l) (EuclideanSpace.single d 1))

lemma s2gP_zero (k d) : s2gP J u z ε ε₀ k d 0 = 0 := by
  simp only [s2gP, s2cut, s2pt_zero, chiP_zero, zero_mul]

lemma s2gQ_zero (k d d' l) : s2gQ J u z ε ε₀ k d d' l 0 = 0 := by
  simp only [s2gQ, s2cut, s2pt_zero, chiP_zero, zero_mul]

variable {J u z ε ε₀}

/-- The support of the cut-off lies where the chart readings are defined. -/
lemma s2cut_support (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ s2Good J u z) :
    ∃ K : Set (Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ), IsClosed K ∧
      (∀ y ∉ K, s2cut ε₀ y = 0) ∧ K ⊆ s2xc z ε ⁻¹' s2Good J u z := by
  refine ⟨s2pt ⁻¹' KP ∩ {y | ‖s2cv y‖ ^ 2 ≤ ε₀ ^ 2 / 2},
    (isClosed_KP.preimage contDiff_s2pt.continuous).inter
      (isClosed_le (contDiff_s2cv.continuous.norm.pow 2) continuous_const), fun y hy => ?_,
    fun y hy => hW _ hy.1 _ ?_⟩
  · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, not_and_or, not_le] at hy
    rcases hy with h | h
    · rw [s2cut, chiP_eq_zero h, zero_mul]
    · rw [s2cut, s2bump_eq_zero hε₀ h.le, mul_zero]
  · have h1 : ‖s2cv y‖ ^ 2 ≤ ε₀ ^ 2 := hy.2.trans (by nlinarith)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε₀.le (by norm_num)).1 h1

variable (J u z ε ε₀)

theorem contDiff_s2gP (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ s2Good J u z) (k d) :
    ContDiff ℝ ∞ (s2gP J u z ε ε₀ k d) := by
  obtain ⟨K, hK, hcK, hKU⟩ := s2cut_support hε₀ hW
  refine s2_contDiff_mul_of_closed (contDiff_s2cut ε₀) hcK hK
    ((isOpen_s2Good hu).preimage (contDiff_s2xc z ε).continuous) hKU ?_
  exact (crdL k).contDiff.comp_contDiffOn (((contDiffOn_s2Pm J u z hu).comp
    (contDiff_s2xc z ε).contDiffOn fun y hy => hy).clm_apply contDiffOn_const)

theorem contDiff_s2gQ (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ s2Good J u z) (k d d' l) :
    ContDiff ℝ ∞ (s2gQ J u z ε ε₀ k d d' l) := by
  obtain ⟨K, hK, hcK, hKU⟩ := s2cut_support hε₀ hW
  refine s2_contDiff_mul_of_closed (contDiff_s2cut ε₀) hcK hK
    ((isOpen_s2Good hu).preimage (contDiff_s2xc z ε).continuous) hKU ?_
  exact (crdL k).contDiff.comp_contDiffOn (((contDiffOn_s2Qm J u z hu (s2Bm d' l)).comp
    (contDiff_s2xc z ε).contDiffOn fun y hy => hy).clm_apply contDiffOn_const)

variable {J u z ε ε₀}

lemma s2gP_eq (hε₀ : 0 < ε₀) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ}
    (hp : s2pt y ∈ closedDisc) (hc : ‖s2cv y‖ ≤ ε₀ / 2) (k d) :
    s2gP J u z ε ε₀ k d y = crd k (s2Pm J u z (s2xc z ε y) (EuclideanSpace.single d 1)) := by
  rw [s2gP, s2cut_eq_one hε₀ hp hc, one_mul]

lemma s2gQ_eq (hε₀ : 0 < ε₀) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ}
    (hp : s2pt y ∈ closedDisc) (hc : ‖s2cv y‖ ≤ ε₀ / 2) (k d d' l) :
    s2gQ J u z ε ε₀ k d d' l y =
      crd k (s2Qm J u z (s2xc z ε y) (s2Bm d' l) (EuclideanSpace.single d 1)) := by
  rw [s2gQ, s2cut_eq_one hε₀ hp hc, one_mul]

end Coef

end S2DegLin

end GWMemoir
