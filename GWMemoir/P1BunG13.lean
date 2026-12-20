import GWMemoir.P1BunG12

/-!
# The zeros of the Cauchy–Riemann section on the ghost-bubble charts `N_{s,j}` over `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116),
Propositions 4.7, 4.23 (pp. 102–118) and Theorem 1.12 (p. 9: the section `∂̄_J` vanishes exactly
at the holomorphic objects), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`.

On a family fitting a tree chart `C` (`P1GBNFit`, `GWMemoir.P1BunG10`), the object of the chart
`N_{s,j}` at `(a, η) ∈ O` with `a ≠ 0` is the glued map `p1NMapSa p1NLoc c β a η_x` on the glued
domain `p1NDomSa s a`, `η_x = p1NEta η` the continuous section represented by `η`
(`GWMemoir.p1nfObj_of_ne`).  Under `ι : E_{u₀} ≃ E_c`, `p1NEta η` is the section `ntKEta C (ι η)`
of the tree chart (`p1gb13_kEta`).  The zeros of the filled section of the tree chart at its
smooth points are known for `a ≠ 0`, `‖η‖ < r₀` and `R(a) > R₀`
(`GWMemoir.nt_fillG_zero_iff_glued_sphTree2_smoothO`); transported by `L`:

* **`p1gb13_zero_iff`**: there are `R₀` and `r₀ > 0` such that at every point `(a, η)` of every
  chart `N_{s,j}` with `a ≠ 0`, `η` a smooth point, `‖η‖ < r₀` and `R(a) > R₀`, the section
  `p1gb10g` vanishes iff the object `Ψ_{N_{s,j}}(a, η)` is holomorphic
  (`∂̄_{jStd} = 0`);
* `p1gb13_zero_exists`: such zeros exist (the identity of `S²` as glued map,
  `GWMemoir.g6_fillG_zero`), on the tree chart.

The fields `hz0`, `hz1` of `P1GBNodal` on `N_{s,j}` ask for this at every point of the chart:
over `a = 0`, at the points `η` which are not smooth, with `‖η‖ ≥ r₀`, and for the gluing
parameters with `R(a) ≤ R₀` (the chart `N_{s,j}` has all `‖a‖ < saA1`); these are not treated
here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The sections `η_x` -/

section Gen

variable (C : NTChart sphTree2 ntCentre2)
  (hE : ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono)
  {A' : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA' : IsStdNeck A')
  {δ' : ℕ → ℝ} (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ') (hD' : P1NDense hA' δ' h0' hmono')
  (hAe : A' = ntA2 C) (hδe : δ' = C.δ)

/-- **`ι` preserves the norm.** -/
theorem p1gb13_ι_norm (x : (p1NEuSc hA' δ' h0' hmono' hD') 0) :
    ‖p1gb10ιG C hE hA' h0' hmono' hD' hAe hδe 0 x‖ = ‖x‖ := by
  subst hAe; subst hδe
  exact p1gb8ι_norm C hE x

/-- **The section `η_x` of `E_{u₀}` is the section of the tree chart at `ι x`.** -/
theorem p1gb13_kEta (x : (p1NEuSc hA' δ' h0' hmono' hD') 0) :
    ntKEta C (p1gb10ιG C hE hA' h0' hmono' hD' hAe hδe 0 x) = p1NEta hA' δ' h0' hmono' hD' x := by
  subst hAe; subst hδe
  change ntKEta C (p1gb8ι C hE 0 x) = _
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA' C.δ h0' hmono' hD' x
  refine ntKEta_eq C (p1nb_isContSection_iff.2 hc) ?_
  rw [p1gb8ι_val]
  exact (p1nb_isRep_iff C).2 hr

end Gen

/-! ## 2. The zeros on `N_{s,j}` -/

section N

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (F : P1GBNFit D)
  (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- The section vanishes iff `f′ ∘ L` does. -/
lemma p1gb13_g_eq_zero_iff (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O) :
    p1gb10g F In h322 s j x = 0 ↔ p1gb10G F x.down.1 = 0 := by
  constructor
  · intro h; exact congrArg ULift.down (congrArg Subtype.val h)
  · intro h; exact Subtype.ext (ULift.ext _ _ h)

/-- **The object of `N_{s,j}` over `a ≠ 0`** is holomorphic iff the glued map
`p1NMapSa p1NLoc c β a (ntKEta C (ι η))` is holomorphic on `p1NDomSa s a`. -/
lemma p1gb13_obj_dbar_iff (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (ha0 : x.down.1.1 ≠ 0) (ha : ‖x.down.1.1‖ < 1 / 2) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd = 0 ↔
      (p1NDomSa s x.down.1.1 ha0 ha).dbar jStd (p1NMapSa p1NLoc (D.cN s j) Neck.stdCutoff
        x.down.1.1 (ntKEta F.C (p1gb10ι F 0 x.down.1.2))) = 0 := by
  change (p1nfObj s (D.hRN s j) x.down).dom.dbar jStd (p1nfObj s (D.hRN s j) x.down).u = 0 ↔ _
  rw [p1nfObj_of_ne s (D.hRN s j) x.down ha0, p1gb13_kEta F.C F.hE D.hA D.CT.h0 D.CT.hmono D.hDN
    F.hA F.hδ]
  exact Iff.rfl

/-- **The zeros of the section of `N_{s,j}` over `a ≠ 0`, at the smooth points near `η = 0` and
for long necks**: there are `R₀` and `r₀ > 0` such that at every `(a, η)` of every chart
`N_{s,j}` with `a ≠ 0`, `η` a smooth point of `E_{u₀}`, `‖η‖ < r₀` and `R(a) > R₀`, the section
`p1gb10g` vanishes iff the object is holomorphic. -/
theorem p1gb13_zero_iff :
    ∃ R₀ : ℝ, ∃ r₀ > 0, ∀ (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O),
      x.down.1.1 ≠ 0 →
      x.down.1.2 ∈ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN).smooth →
      ‖x.down.1.2‖ < r₀ → R₀ < glLength x.down.1.1 →
      (((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd = 0 ↔
        p1gb10g F In h322 s j x = 0) := by
  obtain ⟨R₀, r₀, hr₀, hiff⟩ := nt_fillG_zero_iff_glued_sphTree2_smoothO F.C ntNodeDiscs_centre2
    F.hL F.hs0 (p1gb10_capBall F)
  refine ⟨R₀, r₀, hr₀, fun s j x ha0 hsm hr hR => ?_⟩
  have hyO : x.down.1 ∈ p1gb10O D s j := x.down.2
  have ha : ‖x.down.1.1‖ < 1 / 2 :=
    saA1_half D.hG ((mem_p1NO _ _ _ _ _ _ _ _ _).1 hyO).1
  obtain ⟨⟨hpa, hproj⟩, hpr⟩ := (p1gb10_mem_iff F (D.rN s j) x.down.1).1 hyO
  have hpa' : ‖(p1gb10L F x.down.1).1‖ < ntSpA1 F.C := by
    have : ‖(p1gb10L F x.down.1).1‖ < p1b3A F.C := hpa
    rwa [p1gb9_p1b3A_eq] at this
  have hpr' : ‖(p1gb10L F x.down.1).2‖ < D.rN s j := hpr
  have hpp : p1gb10L F x.down.1 ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc F.C) (ntA0 F.C)
      {x | ‖x‖ < ntPtdRad F.C ntNodeDiscs_centre2} :=
    ⟨hpa'.trans_le (p1gb9_ntSpA1_le_ntA0 F.C),
      hpr'.trans_le ((F.hrR s j).trans (ntIdxRad_le F.C ntNodeDiscs_centre2))⟩
  have hp2s : (p1gb10L F x.down.1).2 ∈ (ntEuSc F.C).smooth :=
    (p1gt_mem_smooth (p1gb10ι F)).1 hsm
  have hnorm : ‖(p1gb10L F x.down.1).2‖ = ‖x.down.1.2‖ :=
    p1gb13_ι_norm F.C F.hE D.hA D.CT.h0 D.CT.hmono D.hDN F.hA F.hδ x.down.1.2
  have key := hiff (p1gb10L F x.down.1) hpp hpa' hproj hp2s (hnorm ▸ hr) ha0 ha hR s (D.cN s j)
  rw [p1gb13_obj_dbar_iff F In h322 s j x ha0 ha, p1gb13_g_eq_zero_iff]
  exact key

end N

/-! ## 3. Zeros exist -/

/-- **The zeros over `a ≠ 0` exist on the tree chart**: on a chart of `GWMemoir.p1gb10_chart`
(`s₀ = 1`, `p1NLoc`, `E_c = E_{u₀}`), for every `M` the filled section with `eⱼ = ntcE C`
vanishes at a point `(a, x)` of `O` with `a ≠ 0`, `R(a) > M`, `x` smooth, whose glued map is the
identity of `S²` (`GWMemoir.g6_fillG_zero`). -/
theorem p1gb13_zero_exists :
    ∃ C : NTChart sphTree2 ntCentre2, (∀ o, C.A.s0 o = 1) ∧ C.L = p1NLoc ∧
      ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono ∧ ∀ M : ℝ,
        ∃ p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0,
          p ∈ p1b3O C (ntPtdRad C ntNodeDiscs_centre2) ∧ p.2 ∈ (ntEuSc C).smooth ∧
          p.1 p1nbJ ≠ 0 ∧ M < glLength (p.1 p1nbJ) ∧
          p1NGl Neck.stdCutoff (p.1 p1nbJ) (p1NPre p1NLoc (ntKEta C p.2)) = id ∧
          ntFillG C ntNodeDiscs_centre2 (fun _ => ntcE C) p = 0 := by
  obtain ⟨C, hs0, -, -, hL, -, hE, hb, -⟩ := p1gb10_chart
  refine ⟨C, hs0, hL, hE, fun M => ?_⟩
  obtain ⟨p, hp, hpa, hO, hsm, ha0, -, hM, -, hgl, hz⟩ :=
    g6_fillG_zero C ntNodeDiscs_centre2 hL hs0 hb M
  refine ⟨p, ⟨⟨?_, hO⟩, hp.2⟩, hsm, ha0, hM, hgl, hz⟩
  change ‖p.1‖ < p1b3A C
  rw [p1gb9_p1b3A_eq]; exact hpa

end GWMemoir
