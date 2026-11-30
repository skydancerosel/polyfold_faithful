import GWMemoir.SaQFred
import GWMemoir.SaQFredDbar
import GWMemoir.SaQSup
import GWMemoir.SaGoodRep

/-!
# The nonlinear Cauchy–Riemann section over `O_q` for a general target `Q`

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.16, and HWZ, *Applications
of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.4 ((4.2) p. 102, Proposition 4.8
p. 104, Proposition 4.23 (1)), at a constant map `u ≡ q` from two spheres joined at a node into a
manifold `Q` with a smooth almost complex structure `J`.

## The set-up

* **The centre.** The sections `η` of `u*TQ` are read in the chart `φ_q` at `q`, and the maps
  into `Q` are `exp_q(η) = φ_q⁻¹(φ_q(q) + η)` (`nodeQ_glued0`, `nodeQ_glued`); the vector `η` does
  not see the translation by `c = φ_q(q)`, so the sections are taken in the atlas of the constant
  map `0` of `E`, the one of `GWMemoir.SaNl`.
* **The structure.** `J` read in the chart and translated by `c` is `J^q` (`saQJq`); its
  extension `J̃` (`saQExt`) is data `NcAnyData E` with `J̃ = J^q` on the ball of radius `ρ`
  (`saQExtRad`).  The data `N` have `N.D = J̃` and `u = 0` (`NcNodeData.withZero`).
* **`O_q`** is the open part `{‖η‖ < ρ / (K + 1)}` of `O` (`saQRadJ`), with `K` the constant of
  `GWMemoir.SaQSup`: the sections of `O_q` have `‖η(y)‖ < ρ < r_q` (`saQ_exists_eta`), so they stay
  in the chart at `q` and `J̃ = J^q` at all their values.

## Main results

* **`saQ_section_identification`**: for every point `x` of `O_q` there is a section `η`
  represented by `x`, with values in the chart; at `a = 0`, `f̃(0, η)` represents the section
  `G(η)`; at every point of the domain, `G(η)(y) = Γ̃(χη, 0)⁻¹ ½ (dη + J^q(χη) dη j)`, the
  operator of `J^χ` read in the chart; and on the core `χ = 1`,
  `G(η)(y) = Γ(w(y), q)⁻¹ Γ_{w(y)→q} ∂̄_J(w)(y)` for the map `w = exp_q ∘ η` into `Q`.
* **`saQFred_witness_Q`**: for every `Q`, `J` and `q` there are an atlas, gluing data and data `N`
  with `N.D = J̃` and `u = 0` on which the nonlinear section over `O_q` is an sc-Fredholm section
  of `K|O_q → O_q`, of index `dim E + 2` at every smooth point of `O_q`.
* **`saQFred_witness_Q_nonconst`**: the same on `Q = ℝ²` with `J(w) = Φ(‖w‖²) J₀ Φ(‖w‖²)⁻¹`
  (`ncAnyWit`) at `q = 0`, where `J` and `J̃` take two different values inside the ball on which
  they agree.

The symplectic form `ω` of the memoir's objects enters the area condition of the stable maps
(`GWMemoir.SaQFam`), not the section, so the statements hold for every `ω`.

At `a ≠ 0` the section is `f̃(a, η) = Θ̂_a (D η + K_a η + Ñ(η))` (`NcNodeData.fN_of_ne`), the
shape (4.18) of the memoir; the identification of that expression with `∂̄_J` of the glued map
`⊕_a exp_q(η)` is not part of these files.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff glLength glTwist)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The data with `u = 0` and the radius of `O_q` -/

/-- The data `N` with the map replaced by the constant `0`. -/
def NcNodeData.withZero {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    (N : NcNodeData E A) : NcNodeData E A :=
  { N with u := 0, u_smooth := contMDiff_const, u_zero := fun _ _ => rfl }

/-- **The radius of `O_q`**: `ρ / (K + 1)`. -/
def saQRadJ (J : AlmostComplexStructure E Q) (q : Q) : ℝ := saQExtRad J q / (saQK E + 1)

lemma saQRadJ_pos (J : AlmostComplexStructure E Q) (q : Q) : 0 < saQRadJ J q :=
  div_pos (saQExtRad_pos J q) (by linarith [saQK_nonneg (E := E)])

/-! ## 2. The sections of `O_q` and the identification -/

section Ident

variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (J : AlmostComplexStructure E Q) (q : Q)

local notation "SE" => secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG (saQRadJ J q)

/-- **The sections of `O_q` stay in the chart at `q`**, with `‖η(y)‖ < ρ`. -/
theorem saQ_exists_eta (x : OQ) :
    ∃ η : Section E twoSpheres, IsContSection (fun _ => (0 : E)) η ∧
      IsRep η ((x.1 : OO) : (linFamDom SE) 0).2.1 ∧ ∀ y, ‖η y‖ < saQExtRad J q := by
  have hmem : ((x.1 : OO) : (linFamDom SE) 0).2.1 ∈ sectionSpace A δ h0 hmono :=
    (ScBanach.mem_levelSub _).1 ((x.1 : OO) : (linFamDom SE) 0).2.2
  obtain ⟨η, hc, -, hr, -⟩ := saGood_of_mem A δ h0 hmono hA hmem
  exact ⟨η, hc, hr, fun y => saQ_norm_lt hc hr x.2 y⟩

/-- **The nonlinear section over `O_q`, identified through the chart at `q`**: every point `x`
of `O_q` represents a section `η` with `‖η‖ < ρ < r_q`; at `a = 0` the filled section `f̃(0, η)`
represents `G(η)`; `G(η)` is the operator of `J^χ` read in the chart; and on the core `χ = 1` it
is `Γ(w, q)⁻¹ ∂̄_J(w)` read in the chart at `q`, for the map `w = exp_q ∘ η` into `Q`. -/
theorem saQ_section_identification (hND : N.D = saQExt J q) (hu : N.u = 0) (x : OQ) :
    ∃ η : Section E twoSpheres, IsRep η ((x.1 : OO) : (linFamDom SE) 0).2.1 ∧
      NodeQSmall q η ∧
      (((x.1 : OO) : (linFamDom SE) 0).1 = 0 →
        IsFormRep (N.G η) (N.fN hsm G δ h0 hmono hA hδ hδ0 hG (x.1 : OO)).1) ∧
      (∀ y, N.G η y = N.D.C (N.chiEta η y) 0 ∘L ((1 / 2 : ℝ) • (dForm η y +
        saQJq J q (N.chiEta η y) ∘L (dForm η y ∘L twoSpheres.j.J y)))) ∧
      ∀ y, N.chi y = 1 → N.G η y =
        Ring.inverse (complexPart (qJMat J q q) (qJMat J q (nodeQ_glued0 q η y))
          (ContinuousLinearMap.id ℝ E)) ∘L
        (tangentCoordChange 𝓘(ℝ, E) (nodeQ_glued0 q η y) q (nodeQ_glued0 q η y) ∘L
          twoSpheres.dbar J (nodeQ_glued0 q η) y) := by
  obtain ⟨η, hc, hr, hη⟩ := saQ_exists_eta N hsm G δ h0 hmono hA hδ hδ0 hG J q x
  refine ⟨η, hr, fun y => (hη y).trans (saQExtRad_lt J q), fun h0x => ?_,
    saQ_G_eq hND hu hη, fun y hy => saQ_G_eq_dbar hND hu hη hy⟩
  have e : ((x.1 : OO) : (linFamDom SE) 0) = ((0 : ℂ), ((x.1 : OO) : (linFamDom SE) 0).2) :=
    Prod.ext h0x rfl
  rw [e]
  exact N.fN_zero_rep hsm G δ h0 hmono hA hδ hδ0 hG hc _ hr

end Ident

/-! ## 3. The witnesses -/

/-- **The nonlinear Cauchy–Riemann section over `O_q` for a general target `Q`**: for every
smooth almost complex structure `J` on `Q` and every `q ∈ Q`, there are an atlas with the
standard neck charts, gluing data and data `N` with `N.D = J̃` (the extension of `J` read in the
chart at `q`) and `u = 0`, on which the nonlinear section restricted to `O_q` is an sc-Fredholm
section of `K|O_q → O_q`, of index `dim E + 2` at every smooth point of `O_q`.  The
identification of the section with `∂̄_J` of the maps into `Q` is
`saQ_section_identification`, whose hypotheses are the first two conclusions. -/
theorem saQFred_witness_Q (J : AlmostComplexStructure E Q) (q : Q) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (N : NcNodeData E A),
      N.D = saQExt J q ∧ N.u = 0 ∧
      (saBundleOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG (saQRadJ_pos J q)).IsScFredholmSection2021
        (saNlSecOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG (saQRadJ J q)) ∧
      ∀ x ∈ (saBaseOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG (saQRadJ_pos J q)).smoothSet,
        ∃ (e₁ : (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 1)
          (hx : e₁ ∈ (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)).lvlSet
            (glueU N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
              nodeWeights_spec.2.2 nodeWeights_spec.1 hG) 1)
          (hs : e₁ ∈ (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)).smoothLvl 1),
          IsScFredholm (derivOpAt (N.isScSmooth_fN hsm G nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) hx hs) ∧
          scIndex (derivOpAt (N.isScSmooth_fN hsm G nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) hx hs) =
            Module.finrank ℝ E + 2 := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) (0 : E)
  obtain ⟨N, hND, -, -, hχc⟩ := NcNodeData.nreg_exists_ncNodeData hA (saQExt J q) 0
  refine ⟨A, hsm, G, hA, hG, N.withZero, hND, rfl,
    saNlSecOr_isScFredholmSection2021 N.withZero hsm G _ _ _ hA _ _ hG hχc (saQRadJ_pos J q),
    fun x hx => ?_⟩
  obtain ⟨e₁, -, hx, hs, h⟩ :=
    saNlSecOr_index N.withZero hsm G _ _ _ hA _ _ hG hχc (saQRadJ_pos J q) x hx
  exact ⟨e₁, hx, hs, h⟩

/-- On the model space the tangent coordinate changes are the identity. -/
lemma saQ_tcc_model (x y z v : E) : tangentCoordChange 𝓘(ℝ, E) x y z v = v := by
  rw [tangentCoordChange_def]
  simp [fderivWithin_univ, chartAt_self_eq]

/-- On the model space `Q = E` at `q = 0`, `J^q = J`. -/
lemma saQJq_model (J : AlmostComplexStructure E E) (v : E) : saQJq J (0 : E) v = J.J v := by
  have he : nodeQ_exp (0 : E) v = v := by
    simp [nodeQ_exp, nodeQ_c, chartAt_self_eq]
  ext w
  simp only [saQJq, qJMat, he, ContinuousLinearMap.comp_apply, saQ_tcc_model]

/-- **Witness with `J` nonconstant in the chart**: on `Q = ℝ²` with `J = ncAnyWit` at `q = 0`, the
nonlinear section over `O_q` is an sc-Fredholm section of `K|O_q → O_q`, and inside the ball of
radius `ρ` on which `J̃ = J^q = J`, both take two different values. -/
theorem saQFred_witness_Q_nonconst :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (N : NcNodeData NcJR2 A),
      N.D = saQExt ncAnyWit.acs (0 : NcJR2) ∧ N.u = 0 ∧
      (∃ v : NcJR2, ‖v‖ < saQExtRad ncAnyWit.acs (0 : NcJR2) ∧
        ncAnyWit.acs.J v ≠ ncAnyWit.acs.J 0 ∧ N.D.acs.J v ≠ N.D.acs.J 0) ∧
      (saBundleOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          (saQRadJ_pos ncAnyWit.acs (0 : NcJR2))).IsScFredholmSection2021
        (saNlSecOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG (saQRadJ ncAnyWit.acs (0 : NcJR2))) := by
  obtain ⟨A, hsm, G, hA, hG, N, hND, hu, hF, -⟩ := saQFred_witness_Q ncAnyWit.acs (0 : NcJR2)
  refine ⟨A, hsm, G, hA, hG, N, hND, hu, ?_, hF⟩
  set ρ := saQExtRad ncAnyWit.acs (0 : NcJR2)
  have hρ : 0 < ρ := saQExtRad_pos _ _
  set v : NcJR2 := (ρ / 2) • EuclideanSpace.single 0 1
  have hv : ‖v‖ = ρ / 2 := by
    simp [v, norm_smul, abs_of_pos hρ]
  have hvρ : ‖v‖ < ρ := by rw [hv]; linarith
  have hne : ncAnyWit.acs.J v ≠ ncAnyWit.acs.J 0 := by
    rw [ncAnyWit_J, ncAnyWit_J, hv, norm_zero]
    exact ncJ_hyp_Jt_ne (ne_of_gt (by rw [zero_pow two_ne_zero]; positivity))
  have h0 : ‖(0 : NcJR2)‖ < ρ := by rw [norm_zero]; exact hρ
  refine ⟨v, hvρ, hne, ?_⟩
  rw [hND, saQExt_J _ _ hvρ, saQExt_J _ _ h0, saQJq_model, saQJq_model]
  exact hne

end GWMemoir
