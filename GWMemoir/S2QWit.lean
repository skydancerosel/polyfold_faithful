import GWMemoir.S2QSc

/-!
# The section at a centre `u : S² → Q` in memoir form, and the case `Q = S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Propositions 4.23 (2) (p. 118) and 4.25 (p. 121), on `sphere3`, for a finite-dimensional target
manifold `Q` with a local addition `L` and an almost complex structure `J`, at a smooth centre
`u : S² → Q`.

* **`q_section_memoir_zero`**: `GWMemoir.S2Q.q_section_memoir` together with `f_u(0) = 0` when
  `u` is `J`-holomorphic;
* `qFu_ncM`: for `Q = S²` with the radial local addition the section is `GWMemoir.s2Fu`;
* **`q_section_memoir_S2`**: the case `Q = S²`, `J = j`, the radial local addition and the
  centre `u = id`, whose image lies in no chart of `S²` (`GWMemoir.ncM_range_not_chart`): an
  atlas with discs in the charts and glue data exist, and on a ball of positive radius the map
  represents `f_u`, is sc-smooth, satisfies Propositions 4.25 and 4.23 (2), and vanishes at `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {u : sphere3.S → Q} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hu in
/-- **The section at a smooth `J`-holomorphic centre `u : S² → Q` in memoir form**: for every
local addition `L` of `Q` there are an atlas at `u` with discs in the charts of `Q` and glue data
such that, for every weight sequence, on a ball of `H^{3,δ₀}_c(S², u*TQ)` every point represents
a continuous section `η` and the map takes it to the representative of `f_u(η)`; the map is
sc-smooth, satisfies Proposition 4.25 and bullet (2) of Proposition 4.23 there, and vanishes at
`0`. -/
theorem q_section_memoir_zero (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)
    (hz : sphere3.dbar J u = 0) :
    ∃ (A : SectionAtlas (E := E) sphere3 u) (hA : DiscsInCharts A) (_ : GlueData A),
      ∃ r > 0, ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ),
        ∃ F : (qSecSc hu hA δ h0 hmono) 0 → (qFibSc J hu hA δ h0 hmono) 0,
          F 0 = 0 ∧
          (∀ x ∈ ball (0 : (qSecSc hu hA δ h0 hmono) 0) r, ∃ η : Section E sphere3,
            IsContSection u η ∧ IsRep η x.1 ∧ IsFormRep (qFu J L u η) (F x).1) ∧
          IsScSmooth (ball 0 r) F ∧ Prop_4_25 (ball 0 r) F ⊥ ⊤ ∧
          ∀ m : ℕ, ∃ r' > 0, ∀ a : (qSecSc hu hA δ h0 hmono) m,
            (qSecSc hu hA δ h0 hmono).toBase m a ∈
              (⊥ : Submodule ℝ ((qSecSc hu hA δ h0 hmono) 0)) →
            ‖(qSecSc hu hA δ h0 hmono).toBase m a‖ < r' →
            ContDiffOn ℝ 1 (fun η : (qSecSc hu hA δ h0 hmono).levelSub ⊤ m =>
              levelMap F m (a + η))
              {η | a + (η : (qSecSc hu hA δ h0 hmono) m) ∈
                (qSecSc hu hA δ h0 hmono).lvlSet (ball 0 r) m} := by
  obtain ⟨A, hA⟩ := exists_sectionAtlas_discsInCharts (E := E) sphere3 u hu.continuous rfl
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  refine ⟨A, hA, G, qRad hu hA J L, qRad_pos hu hA J L, fun δ h0 hmono =>
    ⟨qF J L hu hA G δ h0 hmono, qF_zero J L hu hA G δ h0 hmono hz,
      fun x hx => qF_exists_rep_ball J L hu hA G δ h0 hmono hx,
      isScSmooth_qF_ball J L hu hA G δ h0 hmono, prop_4_25_qF_ball J L hu hA G δ h0 hmono,
      prop_4_23_2_qF_ball J L hu hA G δ h0 hmono⟩⟩

end General

/-! ## The case `Q = S²` -/

/-- For `Q = S²` with the radial local addition, the section of (4.2) is `GWMemoir.s2Fu`. -/
theorem qFu_ncM (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2) :
    qFu J ncM_localAddition u = s2Fu J u := rfl

/-- **The case `Q = S²`**: for `J = j`, the radial local addition and the centre `u = id`, whose
image lies in no chart of `S²`, there are an atlas with discs in the charts and glue data such
that, for every weight sequence, on a ball of positive radius the map represents `f_u`, is
sc-smooth, satisfies Proposition 4.25 and bullet (2) of Proposition 4.23, and vanishes at `0`. -/
theorem q_section_memoir_S2 :
    (∀ v : S2, ¬ range ncMU ⊆ (chartAt E2 v).source) ∧
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A) (_ : GlueData A),
      ∃ r > 0, ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ),
        ∃ F : (qSecSc contMDiff_ncMU hA δ h0 hmono) 0 →
            (qFibSc jStd contMDiff_ncMU hA δ h0 hmono) 0,
          F 0 = 0 ∧
          (∀ x ∈ ball (0 : (qSecSc contMDiff_ncMU hA δ h0 hmono) 0) r,
            ∃ η : Section E2 sphere3, IsContSection ncMU η ∧ IsRep η x.1 ∧
              IsFormRep (s2Fu jStd ncMU η) (F x).1) ∧
          IsScSmooth (ball 0 r) F ∧ Prop_4_25 (ball 0 r) F ⊥ ⊤ ∧
          ∀ m : ℕ, ∃ r' > 0, ∀ a : (qSecSc contMDiff_ncMU hA δ h0 hmono) m,
            (qSecSc contMDiff_ncMU hA δ h0 hmono).toBase m a ∈
              (⊥ : Submodule ℝ ((qSecSc contMDiff_ncMU hA δ h0 hmono) 0)) →
            ‖(qSecSc contMDiff_ncMU hA δ h0 hmono).toBase m a‖ < r' →
            ContDiffOn ℝ 1 (fun η : (qSecSc contMDiff_ncMU hA δ h0 hmono).levelSub ⊤ m =>
              levelMap F m (a + η))
              {η | a + (η : (qSecSc contMDiff_ncMU hA δ h0 hmono) m) ∈
                (qSecSc contMDiff_ncMU hA δ h0 hmono).lvlSet (ball 0 r) m} :=
  ⟨ncM_range_not_chart,
    q_section_memoir_zero contMDiff_ncMU jStd ncM_localAddition dbar_ncMU⟩

end S2Q

end GWMemoir
