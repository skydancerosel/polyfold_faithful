import GWMemoir.P1BunG9
import GWMemoir.P1BunG3
import GWMemoir.NTBundleG6

/-!
# The Cauchy–Riemann section on the ghost-bubble charts `N_{s,j}` of a family `P1GData2` whose
atlas of `twoSpheres` is the atlas `ntA2 C` of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 (the strong bundle
and the filled Cauchy–Riemann section over a chart, Propositions 4.7, 4.23, 4.25, pp. 101–121)
and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`
(`GWMemoir.P1Glob2Data`).

The ghost-bubble charts `N_{s,j}` of `D : P1GData2` live on the parameter space `ℂ ⊕ E_{u₀}` of the
atlas `D.A` of `twoSpheres` with the weights `D.CT.δ`.  When `D.A = ntA2 C` and `D.CT.δ = C.δ`
for a tree chart `C` on `sphTree2` with `E_c = E_{u₀}` (`P1GBNFit D`), the identification
`L = ℓ ⊕ ι` of `GWMemoir.P1BunG8`, `GWMemoir.P1BunG9` transports the Cauchy–Riemann section of
the tree chart to every chart `N_{s,j}`:

* `p1gb10ιG`, **`p1gb10_mem_iffG`**: `ι : E_{u₀} ≃ E_c` for any atlas and weights equal to those
  of `C`, and `(a, η) ∈ O_{N_{s,j}}` iff `L(a, η) ∈ p1b3O C r`;
* `p1gb10DB`: the base retraction of `N_{s,j}`; `p1gb10G`: the section `f′ ∘ L` with
  `eⱼ = ntcE C`; `p1gb10B`, `p1gb10g`: the bundle data and the section of `N_{s,j}` in the sense
  of `GWMemoir.P1BunG3`;
* **`p1gb10_h47`**, **`p1gb10_hch`**: the fields `h47` and `hch` of `P1GBNodal` on `N_{s,j}`;
  **`p1gb10_fredholm`**: the section is sc-Fredholm with tame germs;
* **`p1gb10_chart`**: a tree chart with all the properties asked by `P1GBNFit` except the bound
  on the radii `rN s j`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The identification for an atlas and weights equal to those of the tree chart -/

section Gen

variable (C : NTChart sphTree2 ntCentre2)
  (hE : ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono)
  {A' : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA' : IsStdNeck A')
  {δ' : ℕ → ℝ} (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ') (hD' : P1NDense hA' δ' h0' hmono')
  (hAe : A' = ntA2 C) (hδe : δ' = C.δ)

/-- **`E_{u₀} ≃ E_c`** for an atlas `A' = ntA2 C` and weights `δ' = C.δ`: `p1gb8ι`. -/
def p1gb10ιG : ScIso (p1NEuSc hA' δ' h0' hmono' hD') (ntEuSc C) := by
  subst hAe; subst hδe; exact p1gb8ι C hE

variable (hG' : GlueCharts A') (hσ' : P1NSigDisc A') (hδ0' : 0 < δ' 0)

/-- **The set `O` of the ghost-bubble chart is the preimage of the set `O` of the tree chart**
under `L = ℓ ⊕ ι`. -/
theorem p1gb10_mem_iffG (r : ℝ) (y : (parDom ℂ (p1NEuSc hA' δ' h0' hmono' hD')) 0) :
    y ∈ p1NO hA' δ' h0' hmono' hD' hG' hσ' hδ0' isCutoff_stdCutoff r ↔
      p1gtPar p1gb8ℓ (p1gb10ιG C hE hA' h0' hmono' hD' hAe hδe) 0 y ∈ p1b3O C r := by
  subst hAe; subst hδe; exact p1gb9_mem_iff C hE r y

end Gen

/-! ## 2. The fit of a family with a tree chart -/

/-- **A tree chart fitting the ghost-bubble charts of `D`**: a chart `C` on `sphTree2` with
`D.A = ntA2 C`, `D.CT.δ = C.δ`, necks `s₀ = 1`, local addition `p1NLoc`, `E_c = E_{u₀}`, radii
`rN s j ≤ ntIdxRad C`, and the conclusions of step 7 (`NTFinMainOf`, index `6`) at every smooth
point `e`. -/
structure P1GBNFit {nN nT nC : ℕ} (D : P1GData2 nN nT nC) where
  C : NTChart sphTree2 ntCentre2
  hA : D.A = ntA2 C
  hδ : D.CT.δ = C.δ
  hs0 : ∀ o, C.A.s0 o = 1
  hL : C.L = p1NLoc
  hE : ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono
  hrR : ∀ s j, D.rN s j ≤ ntIdxRad C ntNodeDiscs_centre2
  hmain : ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
    (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
    NTFinMainOf C ntNodeDiscs_centre2 (ntFillG C ntNodeDiscs_centre2 e) 6 6 4

/-! ## 3. The data on `N_{s,j}` -/

section N

/-- The set `O` of the chart `N_{s,j}` of `D`. -/
abbrev p1gb10O {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (s : Fin 3) (j : Fin nN) :=
  p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff (D.rN s j)

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (F : P1GBNFit D)

set_option hygiene false in
local notation "EU" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C)

/-- `ι : E_{u₀} ≃ E_c` on the charts `N_{s,j}` of `D`. -/
abbrev p1gb10ι : ScIso (EU) (ntEuSc F.C) :=
  p1gb10ιG F.C F.hE D.hA D.CT.h0 D.CT.hmono D.hDN F.hA F.hδ

/-- `L = ℓ ⊕ ι` on the charts `N_{s,j}` of `D`. -/
abbrev p1gb10L := p1gtPar p1gb8ℓ (p1gb10ι F) 0

theorem p1gb10_mem_iff (r : ℝ) (y : (parDom ℂ (EU)) 0) :
    y ∈ p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff r ↔
      p1gb10L F y ∈ p1b3O F.C r :=
  p1gb10_mem_iffG F.C F.hE D.hA D.CT.h0 D.CT.hmono D.hDN F.hA F.hδ D.hG D.hσ D.CT.hδ0 r y

/-- **The base retraction of `N_{s,j}`**: the retraction of the tree chart conjugated by `L`. -/
abbrev p1gb10DB (s : Fin 3) (j : Fin nN) : P1BgBase (p1gb10O D s j) (ΦN) :=
  p1gb7Base p1gb8ℓ (p1gb10ι F) p1gb8ℓ_norm (p1gb10_mem_iff F (D.rN s j))
    (p1b3DB F.C ntNodeDiscs_centre2 (F.hrR s j))

/-- **The Cauchy–Riemann section on `N_{s,j}`**: `f′ ∘ L`, `f′` the filled section of the tree
chart with `eⱼ = ntcE C`. -/
def p1gb10G : (parDom ℂ (EU)) 0 → (ΦN).X 0 :=
  ntFillG F.C ntNodeDiscs_centre2 (fun _ => ntcE F.C) ∘ p1gb10L F

lemma p1gb10G_apply (y : (parDom ℂ (EU)) 0) :
    p1gb10G F y = ntFillG F.C ntNodeDiscs_centre2 (fun _ => ntcE F.C) (p1gb10L F y) := rfl

/-- `NTCapBall` on the fitting chart. -/
lemma p1gb10_capBall : NTCapBall F.C (ntPtdRad F.C ntNodeDiscs_centre2) :=
  ntCapBall_p1NLoc F.C F.hL _

/-- **The section lies in the fibres** over `O_{N_{s,j}}`. -/
theorem p1gb10_hgK (s : Fin 3) (j : Fin nN) :
    ∀ x ∈ p1gb10O D s j, (ΦN).P x.1 0 (p1gb10G F x) = p1gb10G F x :=
  p1gb7_hgK p1gb8ℓ (ι := p1gb10ι F) (hℓ := p1gb8ℓ_norm) (hO := p1gb10_mem_iff F (D.rN s j))
    (p1b3_hgK F.C (p1b4_inFib F.C ntNodeDiscs_centre2 (p1gb10_capBall F)
      (ntDeNear_ntcE F.C (ntCentreUp_two F.C) 1) (F.hrR s j)))

/-- **Proposition 4.7 for the section** on the domain of the base retraction of `N_{s,j}`. -/
theorem p1gb10_prop_4_7 (s : Fin 3) (j : Fin nN) :
    Prop_4_7 (p1gb10DB F s j).r.U (p1gb10G F) :=
  p1gb7_prop_4_7 p1gb8ℓ (p1b3DB F.C ntNodeDiscs_centre2 (F.hrR s j))
    (p1b3_h47 F.C (F.hrR s j) (F.hmain fun _ => ntcE_smooth F.C))

/-- **`P1BgPoint` for the section** at every smooth point of `O_{N_{s,j}}`. -/
theorem p1gb10_point (s : Fin 3) (j : Fin nN) :
    ∀ y ∈ p1gb10O D s j, y ∈ (parDom ℂ (EU)).smooth → P1BgPoint (p1gb10DB F s j) (p1gb10G F) y := by
  have he : ∀ _ : Fin sphTree2.k, ntcE F.C ∈
      (sectionSc F.C.A F.C.δ F.C.h0 F.C.hmono (ntPart_secDense F.C)).smooth :=
    fun _ => ntcE_smooth F.C
  have hmain := F.hmain he
  have h47 := p1b3_h47 F.C (F.hrR s j) hmain
  have hin := p1b4_inputs F.C ntNodeDiscs_centre2 (F.hrR s j) (p1gb10_capBall F)
    (ntDeNear_ntcE F.C (ntCentreUp_two F.C) 1)
    (p1b4_tree_inputs F.C ntNodeDiscs_centre2 (F.hrR s j) (p1gb10_capBall F) he hmain)
  intro y hy hys
  exact p1gb7_point p1gb8ℓ (p1b3DB F.C ntNodeDiscs_centre2 (F.hrR s j)) h47.1 hys hy
    (p1b3_tree_point F.C (F.hrR s j) hmain hin _ ((p1gb10_mem_iff F (D.rN s j) y).1 hy)
      ((p1gt_mem_smooth (p1gtPar p1gb8ℓ (p1gb10ι F))).1 hys))

variable (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The bundle data on `N_{s,j}`**: the strong bundle with fibres `ρ_{(a)}(F_c)` over
`O_{N_{s,j}}`. -/
abbrev p1gb10B (s : Fin 3) (j : Fin nN) :
    GwIsoBunData (p1gbΨ D In h322 (.N s j)).toUniformizer (ULift.{1} ((ΦN).X 0)) :=
  p1gbNData D In h322 s j (p1gb10DB F s j)

/-- **The Cauchy–Riemann section on `N_{s,j}`** as values in the fibres. -/
abbrev p1gb10g (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O) :
    (p1gb10B F In h322 s j).rep.L x :=
  p1gbNG D In h322 s j (p1gb10_hgK F s j) x

/-- **The field `h47` of `P1GBNodal` on `N_{s,j}`.** -/
theorem p1gb10_h47 (s : Fin 3) (j : Fin nN) :
    Prop_4_7_section (p1gb10B F In h322 s j).B
      fun z => (p1gb10B F In h322 s j).lift z (p1gb10g F In h322 s j z) :=
  p1gbN_h47 D In h322 s j (p1gb10_hgK F s j) (p1gb10_prop_4_7 F s j)

/-- **The field `hch` of `P1GBNodal` on `N_{s,j}`**: `ChartProps` at every smooth point. -/
theorem p1gb10_hch (s : Fin 3) (j : Fin nN) :
    ∀ x ∈ (p1gbΨ D In h322 (.N s j)).P.smoothSet,
      ChartProps (B := (p1gb10B F In h322 s j).B)
        (fun z => (p1gb10B F In h322 s j).lift z (p1gb10g F In h322 s j z)) x :=
  p1gbN_hch D In h322 s j (p1gb10_hgK F s j) (p1gb10_prop_4_7 F s j).1 (p1gb10_point F s j)

/-- **The section over `N_{s,j}` is sc-Fredholm with tame germs.** -/
theorem p1gb10_fredholm (s : Fin 3) (j : Fin nN) :
    (p1gb10B F In h322 s j).B.IsScFredholmSection
        (fun z => (p1gb10B F In h322 s j).lift z (p1gb10g F In h322 s j z)) ∧
      (p1gb10B F In h322 s j).B.IsScFredholmSectionTame
        (fun z => (p1gb10B F In h322 s j).lift z (p1gb10g F In h322 s j z)) :=
  p1gbN_fredholm D In h322 s j (p1gb10_hgK F s j) (p1gb10_prop_4_7 F s j) (p1gb10_point F s j)

end N

/-! ## 4. A fitting tree chart -/

/-- **A tree chart for the ghost-bubble charts**: a chart `C` on `sphTree2` at `ntCentre2` with
necks `s₀ = 1` (on `ntA2 C` as well), `NeckSmooth`, local addition `p1NLoc`, weights
`nodeWeights`, `E_c = E_{u₀}`, `NTCapBall`, and the conclusions of step 7 with the index `6` at
every smooth point `e`. -/
theorem p1gb10_chart :
    ∃ C : NTChart sphTree2 ntCentre2, (∀ o, C.A.s0 o = 1) ∧ (∀ j, (ntA2 C).s0 j = 1) ∧
      NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.δ = nodeWeights ∧
      ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono ∧
      NTCapBall C (ntPtdRad C ntNodeDiscs_centre2) ∧
      ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTFinMainOf C ntNodeDiscs_centre2 (ntFillG C ntNodeDiscs_centre2 e) 6 6 4 := by
  obtain ⟨C, h1, hN, hL, -, hδ, hs, hσ⟩ := p1nb_exists_chart sphTree2 {0} _ ntSig2
    (fun l l' _ => Subsingleton.elim l l') (fun l => by simp [ntSig2, NTSph.proj_comp])
    (fun l vb => nt_comp_not_mem_ntCap (by rw [nt_pt_coe2 (by decide), abs_zero]; norm_num) vb)
  have hend : sphTree2.endPt (0, true) ∈ sphTree2.X.nodalPts :=
    (nt_endPt_nodal_iff sphTree2 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩
  have hσ1 : ∀ l, C.σ l = Sum.inl (pt 1) := fun l => by rw [hσ]; rfl
  refine ⟨C, h1, h1, hN, hL, hδ, p1nb_ntEu_eq C (l₀ := Fin.cast hs.symm 0) hσ1,
    ntCapBall_p1NLoc C hL _, fun he => ?_⟩
  have h := nt_mainG (C := C) (hcap := ntNodeDiscs_centre2) hL (by rw [hs]; norm_num) hend he
  refine h.congr ?_ ?_ ?_ <;> rw [hs] <;> rfl

end GWMemoir
