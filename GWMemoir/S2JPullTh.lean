import GWMemoir.S2JFredTh

/-!
# The frame `dΨ` from `(u*TS², Ψ^* j)` to `((Ψ ∘ u)*TS², j)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 4.6 (p. 101), on `sphere3`, `Q = S²`.  For a diffeomorphism `Ψ` of `S²`
and `J = Ψ^* j` (`GWMemoir.nodeKT_pullJ`), the bundle map `dΨ ∘ u : u*TS² → (Ψ ∘ u)*TS²`
carries `J` to `j`.  Read in the charts at `w` and `Ψ w` it is `Ψ̃(x) = T dΨ T` (`s2PT`), and

  `Ψ̃⁻¹ Q_j(x, 0)(Ψ̃ M) = Q_J(x, 0)(M)`  (`s2_PT_Qm`),

so the first-order part of the linearization of `f_u` for `J` is the one of `f_{Ψ ∘ u}` for `j`
conjugated by `dΨ`.

* `s2PT`, `s2PT_eq`, `contDiffAt_s2PT`, `isUnit_tcMat_diffeo`, **`tcMat_pullJ_comm`**;
* **`s2_PT_Qm`**;
* `s2PL`, `s2PLi`, `bunSmoothD_PL`, `bunSmoothD_PLi`, `bunMat_PLi_inv`;
* `isAntiOff_bunJ2`; **`s2PFib`**: `ζ ↦ dΨ⁻¹ ∘ ζ` from the fibre for `j` over `Ψ ∘ u` to the
  fibre for `J` over `u`, with `s2PFib_isFormRep`;
* **`exists_s2PSec`**: `ξ ↦ dΨ ∘ ξ` from the section space at `u` to the one at `Ψ ∘ u`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

namespace S2DegLin

namespace S2J

/-! ## 1. `dΨ` in the charts -/

section PT

variable (Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)

/-- **`dΨ` read in the charts at `w` and at `Ψ w`**, at the point with coordinate `x`. -/
def s2PT (w : S2) (x : E2) : E2 →L[ℝ] E2 := tcMat Ψ w ((extChartAt 𝓘(ℝ, E2) w).symm x)

variable {Ψ}

lemma s2PT_eq {w y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) w).source) :
    s2PT Ψ w (extChartAt 𝓘(ℝ, E2) w y) = tcMat Ψ w y := by
  rw [s2PT, (extChartAt 𝓘(ℝ, E2) w).left_inv hy]

/-- `Ψ̃` is smooth where `Ψ` maps into the chart at `Ψ w`. -/
lemma contDiffAt_s2PT {w : S2} {x : E2}
    (hx : Ψ ((extChartAt 𝓘(ℝ, E2) w).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (Ψ w)).source) :
    ContDiffAt ℝ ∞ (s2PT Ψ w) x := by
  have h1 : (extChartAt 𝓘(ℝ, E2) w).symm x ∈ (chartAt E2 w).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact s2_symm_mem_source w x
  have h2 : Ψ ((extChartAt 𝓘(ℝ, E2) w).symm x) ∈ (chartAt E2 (Ψ w)).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact hx
  have h := (contMDiffAt_tcMat Ψ.contMDiff h1 h2).comp x (contMDiff_s2_symm w x)
  exact contMDiffAt_iff_contDiffAt.1 h

/-- The inverse of `tcMat Ψ w q` is `tcMat Ψ⁻¹ (Ψ w) (Ψ q)`. -/
lemma tcMat_symm_comp {w q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) w).source)
    (hq' : Ψ q ∈ (extChartAt 𝓘(ℝ, E2) (Ψ w)).source) :
    tcMat Ψ.symm (Ψ w) (Ψ q) ∘L tcMat Ψ w q = ContinuousLinearMap.id ℝ E2 ∧
      tcMat Ψ w q ∘L tcMat Ψ.symm (Ψ w) (Ψ q) = ContinuousLinearMap.id ℝ E2 := by
  have e : tcMat Ψ.symm (Ψ w) (Ψ q) = (tangentCoordChange 𝓘(ℝ, E2) q w q).comp
      ((nodeKT_dinv Ψ q).comp (tangentCoordChange 𝓘(ℝ, E2) (Ψ w) (Ψ q) (Ψ q))) := by
    unfold tcMat nodeKT_dinv
    simp only [Diffeomorph.symm_apply_apply]
    rfl
  have e' : tcMat Ψ w q = (tangentCoordChange 𝓘(ℝ, E2) (Ψ q) (Ψ w) (Ψ q)).comp
      ((nodeKT_d Ψ q).comp (tangentCoordChange 𝓘(ℝ, E2) w q q)) := rfl
  rw [e, e']
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun v => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      s2_tcc_inv (Ψ w) (Ψ q) hq', nodeKT_dinv_d, s2_tcc_inv' w q hq]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      s2_tcc_inv w q hq, nodeKT_d_dinv, s2_tcc_inv' (Ψ w) (Ψ q) hq']

lemma isUnit_tcMat_diffeo {w q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) w).source)
    (hq' : Ψ q ∈ (extChartAt 𝓘(ℝ, E2) (Ψ w)).source) : IsUnit (tcMat Ψ w q) :=
  ⟨⟨tcMat Ψ w q, tcMat Ψ.symm (Ψ w) (Ψ q), (tcMat_symm_comp hq hq').2,
    (tcMat_symm_comp hq hq').1⟩, rfl⟩

lemma inverse_tcMat_diffeo {w q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) w).source)
    (hq' : Ψ q ∈ (extChartAt 𝓘(ℝ, E2) (Ψ w)).source) :
    Ring.inverse (tcMat Ψ w q) = tcMat Ψ.symm (Ψ w) (Ψ q) := by
  have e : tcMat Ψ w q = ((⟨tcMat Ψ w q, tcMat Ψ.symm (Ψ w) (Ψ q), (tcMat_symm_comp hq hq').2,
      (tcMat_symm_comp hq hq').1⟩ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) := rfl
  rw [e, Ring.inverse_unit]
  rfl

/-- **`dΨ` carries `Ψ^* j` to `j`**, in the charts: `j̃ Ψ̃ = Ψ̃ J̃`. -/
theorem tcMat_pullJ_comm {w q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) w).source)
    (hq' : Ψ q ∈ (extChartAt 𝓘(ℝ, E2) (Ψ w)).source) :
    qJMat jStd (Ψ w) (Ψ q) ∘L tcMat Ψ w q = tcMat Ψ w q ∘L qJMat (nodeKT_pullJ Ψ jStd) w q := by
  have hh := nodeKT_pullJ_holo Ψ jStd q
  refine ContinuousLinearMap.ext fun v => ?_
  have hh' := congrArg (fun L => L (tangentCoordChange 𝓘(ℝ, E2) w q q v)) hh
  simp only [ContinuousLinearMap.comp_apply] at hh'
  change tangentCoordChange 𝓘(ℝ, E2) (Ψ q) (Ψ w) (Ψ q) (jStd.J (Ψ q)
      (tangentCoordChange 𝓘(ℝ, E2) (Ψ w) (Ψ q) (Ψ q) (tangentCoordChange 𝓘(ℝ, E2) (Ψ q) (Ψ w)
        (Ψ q) (nodeKT_d Ψ q (tangentCoordChange 𝓘(ℝ, E2) w q q v))))) =
    tangentCoordChange 𝓘(ℝ, E2) (Ψ q) (Ψ w) (Ψ q) (nodeKT_d Ψ q
      (tangentCoordChange 𝓘(ℝ, E2) w q q (tangentCoordChange 𝓘(ℝ, E2) q w q
        ((nodeKT_pullJ Ψ jStd).J q (tangentCoordChange 𝓘(ℝ, E2) w q q v)))))
  rw [s2_tcc_inv (Ψ w) (Ψ q) hq', s2_tcc_inv w q hq, hh']

end PT

/-! ## 2. The first-order part -/

section Qm

variable {Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞} {u : sphere3.S → S2}

/-- The second centre `Ψ ∘ u`. -/
abbrev s2Pv (Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (u : sphere3.S → S2) :
    sphere3.S → S2 :=
  fun y => Ψ (u y)

lemma s2PT_U {z : S2} {x : E2} (hx : x ∈ s2UDom u z) :
    s2PT Ψ (u z) (s2U u z x) = tcMat Ψ (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) :=
  s2PT_eq hx

lemma isUnit_s2PT_U {z : S2} {x : E2} (hx : x ∈ s2UDom u z) (hx' : x ∈ s2UDom (s2Pv Ψ u) z) :
    IsUnit (s2PT Ψ (u z) (s2U u z x)) := by
  rw [s2PT_U hx]; exact isUnit_tcMat_diffeo hx hx'

lemma contDiffAt_s2PT_U {z : S2} {x : E2} (hx : x ∈ s2UDom u z)
    (hx' : x ∈ s2UDom (s2Pv Ψ u) z) : ContDiffAt ℝ ∞ (s2PT Ψ (u z)) (s2U u z x) := by
  refine contDiffAt_s2PT ?_
  rw [s2U_symm hx]; exact hx'

/-- **The first-order part for `Ψ^* j` at `u` is the one for `j` at `Ψ ∘ u` conjugated by
`dΨ`**: `Ψ̃⁻¹ Q_j(x, 0)(Ψ̃ M) = Q_J(x, 0)(M)`, `Ψ̃ = Ψ̃(U x)`. -/
theorem s2_PT_Qm {z : S2} {x : E2} (hx : x ∈ s2UDom u z) (hx' : x ∈ s2UDom (s2Pv Ψ u) z)
    (M : E2 →L[ℝ] E2) :
    Ring.inverse (s2PT Ψ (u z) (s2U u z x)) ∘L
        s2Qm jStd (s2Pv Ψ u) z (x, 0) (s2PT Ψ (u z) (s2U u z x) ∘L M) =
      s2Qm (nodeKT_pullJ Ψ jStd) u z (x, 0) M := by
  rw [s2Qm_zero, s2Qm_zero]
  refine s2_th_conj_alg (isUnit_s2PT_U hx hx') ?_
  have e1 : s2J jStd (s2Pv Ψ u z) (s2U (s2Pv Ψ u) z x) =
      qJMat jStd (Ψ (u z)) (Ψ (u ((extChartAt 𝓘(ℝ, E2) z).symm x))) := by
    unfold s2J; rw [s2U_symm hx']
  have e2 : s2J (nodeKT_pullJ Ψ jStd) (u z) (s2U u z x) =
      qJMat (nodeKT_pullJ Ψ jStd) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) := by
    unfold s2J; rw [s2U_symm hx]
  rw [e1, e2, s2PT_U hx]
  exact tcMat_pullJ_comm hx hx'

end Qm

/-! ## 3. The bundle maps `dΨ ∘ u`, `dΨ⁻¹ ∘ u` -/

section Bun

variable {Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞} {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)

variable (Ψ u) in
/-- `dΨ ∘ u : T_{u y} S² → T_{Ψ (u y)} S²`. -/
def s2PL (y : sphere3.S) : E2 →L[ℝ] E2 := nodeKT_d Ψ (u y)

variable (Ψ u) in
/-- `dΨ⁻¹ ∘ u : T_{Ψ (u y)} S² → T_{u y} S²`. -/
def s2PLi (y : sphere3.S) : E2 →L[ℝ] E2 := nodeKT_dinv Ψ (u y)

include hu in
lemma contMDiff_s2Pv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (s2Pv Ψ u) :=
  Ψ.contMDiff.comp hu

lemma bunMat_s2PL (c y : sphere3.S) :
    bunMat u (s2Pv Ψ u) (s2PL Ψ u) c y = tcMat Ψ (u c) (u y) := rfl

lemma bunMat_s2PLi (c y : sphere3.S) :
    bunMat (s2Pv Ψ u) u (s2PLi Ψ u) c y = tcMat Ψ.symm (Ψ (u c)) (Ψ (u y)) := by
  unfold tcMat bunMat s2PLi nodeKT_dinv s2Pv
  simp only [Diffeomorph.symm_apply_apply]
  rfl

include hu in
lemma bunSmoothD_PL : BunSmoothD u (s2Pv Ψ u) (s2PL Ψ u) := fun _ y₁ h1 h2 =>
  (contMDiffAt_tcMat Ψ.contMDiff h1 h2).comp y₁ (hu y₁)

include hu in
lemma bunSmoothD_PLi : BunSmoothD (s2Pv Ψ u) u (s2PLi Ψ u) := fun c y₁ h1 h2 => by
  have h2' : Ψ.symm (Ψ (u y₁)) ∈ (chartAt E2 (Ψ.symm (Ψ (u c)))).source := by
    simp only [Diffeomorph.symm_apply_apply]; exact h2
  refine ContMDiffAt.congr_of_eventuallyEq
    (f := fun y : sphere3.S => tcMat Ψ.symm (Ψ (u c)) (Ψ (u y))) ?_
    (Eventually.of_forall fun y => bunMat_s2PLi c y)
  exact (contMDiffAt_tcMat Ψ.symm.contMDiff h1 h2').comp y₁ (contMDiff_s2Pv hu y₁)

/-- The chart reading of `dΨ⁻¹` is the inverse of the chart reading of `dΨ`. -/
lemma bunMat_PLi_inv {z : S2} {x : E2} (hx : x ∈ s2UDom u z) (hx' : x ∈ s2UDom (s2Pv Ψ u) z) :
    bunMat (s2Pv Ψ u) u (s2PLi Ψ u) z ((extChartAt 𝓘(ℝ, E2) z).symm x) =
      Ring.inverse (s2PT Ψ (u z) (s2U u z x)) := by
  refine (bunMat_s2PLi (Ψ := Ψ) (u := u) z ((extChartAt 𝓘(ℝ, E2) z).symm x)).trans ?_
  rw [s2PT_U hx, inverse_tcMat_diffeo hx hx']

lemma s2PLi_PL (y : sphere3.S) (v : E2) : s2PLi Ψ u y (s2PL Ψ u y v) = v :=
  nodeKT_dinv_d Ψ (u y) v

lemma s2PL_PLi (y : sphere3.S) (v : E2) : s2PL Ψ u y (s2PLi Ψ u y v) = v :=
  nodeKT_d_dinv Ψ (u y) v

/-- `dΨ` carries `Ψ^* j` to `j`. -/
lemma s2PL_comm (y : sphere3.S) (v : E2) :
    jStd.J (s2Pv Ψ u y) (s2PL Ψ u y v) = s2PL Ψ u y ((nodeKT_pullJ Ψ jStd).J (u y) v) := by
  have h := congrArg (fun L => L v) (nodeKT_pullJ_holo Ψ jStd (u y))
  simp only [ContinuousLinearMap.comp_apply] at h
  exact h.symm

/-- `dΨ⁻¹` carries `j` to `Ψ^* j`. -/
lemma s2PLi_comm (y : sphere3.S) (v : E2) :
    (nodeKT_pullJ Ψ jStd).J (u y) (s2PLi Ψ u y v) = s2PLi Ψ u y (jStd.J (s2Pv Ψ u y) v) := by
  have h := s2PL_comm (Ψ := Ψ) (u := u) y (s2PLi Ψ u y v)
  rw [s2PL_PLi] at h
  rw [h, s2PLi_PL]

/-- A bundle map from `u*TS²` to `u'*TS²` carrying `J₁` to `J₂` carries `J₁`-anti-linear forms
to `J₂`-anti-linear forms. -/
theorem isAntiOff_bunJ2 {u u' : sphere3.S → S2} {J₁ J₂ : AlmostComplexStructure E2 S2}
    {L : sphere3.S → E2 →L[ℝ] E2} (hJ : ∀ y v, J₂.J (u' y) (L y v) = L y (J₁.J (u y) v))
    {ξ : Form E2 sphere3} (h : IsAntiOff J₁ sphere3 u ξ) :
    IsAntiOff J₂ sphere3 u' fun y => (L y).comp (ξ y) := fun x hx => by
  have hd := (NodalSurface.mem_antiLinearForms J₁ sphere3).1 (h x hx)
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  change J₂.J (u' x) (L x (ξ x v)) = -(L x (ξ x (sphere3.j.J x v)))
  rw [hJ, ← map_neg, ← hd v]

end Bun

/-! ## 4. The fibres and the section spaces -/

section Fib

variable {Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞} {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (hD : DiscsInChartsAt (s2Pv Ψ u) A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `ζ ↦ dΨ⁻¹ ∘ ζ` on the fibre blocks. -/
abbrev s2PFibOp : ScOperator (fibreBlocks (reAtlasD (s2Pv Ψ u) A hD) δ h0 hmono)
    (fibreBlocks A δ h0 hmono) :=
  bunFibOpD (hD := discsInChartsAt_reAtlasD hA) (contMDiff_s2Pv hu) hu (bunSmoothD_PLi hu)
    discsInCharts_reAtlasD δ h0 hmono

/-- `ξ ↦ dΨ ∘ ξ` on the fibre blocks. -/
abbrev s2PFibOp' : ScOperator (fibreBlocks A δ h0 hmono)
    (fibreBlocks (reAtlasD (s2Pv Ψ u) A hD) δ h0 hmono) :=
  bunFibOpD (hD := hD) hu (contMDiff_s2Pv hu) (bunSmoothD_PL hu) hA δ h0 hmono

variable {δ h0 hmono}

lemma s2PFibOp_isFormRep {ζ : Form E2 sphere3}
    {v : (fibreBlocks (reAtlasD (s2Pv Ψ u) A hD) δ h0 hmono) 0} (hv : IsFormRep ζ v) :
    IsFormRep (fun y => (s2PLi Ψ u y).comp (ζ y)) (s2PFibOp hu hA hD δ h0 hmono 0 v) :=
  bunFibOpD_isFormRep (hD := discsInChartsAt_reAtlasD hA) (contMDiff_s2Pv hu) hu
    (bunSmoothD_PLi hu) discsInCharts_reAtlasD hv

lemma s2PFibOp'_isFormRep {ξ : Form E2 sphere3} {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : IsFormRep ξ v) :
    IsFormRep (A := reAtlasD (s2Pv Ψ u) A hD) (fun y => (s2PL Ψ u y).comp (ξ y))
      (s2PFibOp' hu hA hD δ h0 hmono 0 v) :=
  bunFibOpD_isFormRep (hD := hD) hu (contMDiff_s2Pv hu) (bunSmoothD_PL hu) hA hv

variable (δ h0 hmono)

/-- **`ζ ↦ dΨ⁻¹ ∘ ζ` is an sc-isomorphism from the fibre for `j` over `Ψ ∘ u` to the fibre
for `Ψ^* j` over `u`.** -/
def s2PFib : ScIso (s2FibSc jStd (contMDiff_s2Pv hu) (discsInCharts_reAtlasD (hD := hD)) δ h0
    hmono) (s2FibSc (nodeKT_pullJ Ψ jStd) hu hA δ h0 hmono) :=
  ScIso.ofInverse (formsDense_of_discsInCharts rfl sphere3_chartsOnto (contMDiff_s2Pv hu) jStd
      (reAtlasD (s2Pv Ψ u) A hD) discsInCharts_reAtlasD δ h0 hmono)
    (formsDense_of_discsInCharts rfl sphere3_chartsOnto hu (nodeKT_pullJ Ψ jStd) A hA δ h0
      hmono)
    (s2PFibOp hu hA hD δ h0 hmono) (s2PFibOp' hu hA hD δ h0 hmono)
    (fun x hx => by
      rw [fibreSpace_eq_formsSub] at hx ⊢
      obtain ⟨ξ, ha, hr⟩ := hx
      exact ⟨_, isAntiOff_bunJ2 (fun y v => s2PLi_comm y v) ha, s2PFibOp_isFormRep hu hA hD hr⟩)
    (fun y hy => by
      rw [fibreSpace_eq_formsSub] at hy ⊢
      obtain ⟨ζ, ha, hr⟩ := hy
      exact ⟨_, isAntiOff_bunJ2 (fun y v => s2PL_comm y v) ha,
        s2PFibOp'_isFormRep hu hA hD hr⟩)
    (fun x hx => by
      rw [fibreSpace_eq_formsSub] at hx
      obtain ⟨ξ, -, hr⟩ := hx
      have h := s2PFibOp'_isFormRep hu hA hD (s2PFibOp_isFormRep hu hA hD hr)
      have e : (fun y => (s2PL Ψ u y).comp ((s2PLi Ψ u y).comp (ξ y))) = ξ :=
        funext fun y => ContinuousLinearMap.ext fun v => s2PL_PLi y _
      rw [e] at h
      exact h.unique hr)
    (fun y hy => by
      rw [fibreSpace_eq_formsSub] at hy
      obtain ⟨ζ, -, hr⟩ := hy
      have h := s2PFibOp_isFormRep hu hA hD (s2PFibOp'_isFormRep hu hA hD hr)
      have e : (fun y => (s2PLi Ψ u y).comp ((s2PL Ψ u y).comp (ζ y))) = ζ :=
        funext fun y => ContinuousLinearMap.ext fun v => s2PLi_PL y _
      rw [e] at h
      exact h.unique hr)

/-- **`s2PFib` maps the representatives of `ζ` to those of `dΨ⁻¹ ∘ ζ`.** -/
theorem s2PFib_isFormRep {ζ : Form E2 sphere3}
    {v : (s2FibSc jStd (contMDiff_s2Pv hu) (discsInCharts_reAtlasD (hD := hD)) δ h0 hmono) 0}
    (hv : IsFormRep (A := reAtlasD (s2Pv Ψ u) A hD) ζ v.1) :
    IsFormRep (fun y => (s2PLi Ψ u y).comp (ζ y)) (s2PFib hu hA hD δ h0 hmono 0 v).1 :=
  s2PFibOp_isFormRep hu hA hD hv

/-- **`ξ ↦ dΨ ∘ ξ` is an sc-isomorphism from the section space at `u` to the one at
`Ψ ∘ u`.** -/
theorem exists_s2PSec :
    ∃ I : ScIso (s2SecSc hu hA δ h0 hmono)
      (s2SecSc (contMDiff_s2Pv hu) (discsInCharts_reAtlasD (hD := hD)) δ h0 hmono),
      ∀ (η : Section E2 sphere3) (v : (s2SecSc hu hA δ h0 hmono) 0),
        IsRep η v.1 → IsRep (A := reAtlasD (s2Pv Ψ u) A hD) (fun y => s2PL Ψ u y (η y))
          (I 0 v).1 :=
  exists_bunSecIsoD hu (contMDiff_s2Pv hu) (bunSmoothD_PL hu) (bunSmoothD_PLi hu)
    (fun y v => s2PLi_PL y v) (fun y v => s2PL_PLi y v) hA δ h0 hmono _ _

end Fib

end S2J

end S2DegLin

end GWMemoir
