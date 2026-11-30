import GWMemoir.SaQFredQ

/-!
# The nonlinear section over `O_q` at `a ≠ 0`, on the core of the glued domain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, p. 13), (4.2) (p. 102), (4.18) and (4.28) (p. 124), at a constant map `u ≡ q` into a
manifold `Q` with a smooth almost complex structure `J`, for `a ≠ 0`.

## The core of `Z_a`

The glued domain is `S_a = (S \ (D_x ∪ D_y)) ∪ Z_a` (`nodeU_Sa`): its core `S \ (D_x ∪ D_y)`
(`nodeU_Core`) is a part of `S`, and there the glued map `w_a = ⊕_a exp_q(η)` is
`exp_q(η)` itself (`nodeQ_glued_centre`).  The core `χ = 1` of the data `N` lies in one disc chart
of the atlas (`NcNodeData.chi_disc`).

## The section at `a ≠ 0`

By `fN_of_ne`, `f̃(a, η) = Θ̂_a (D η + K_a η + Ñ(η))`.  The operators `K_a` (`glKL`) and
`1 − π̂_a` (`glTheta`) act on the neck blocks only, with disc component `0`; so the disc blocks of
`f̃(a, η)` are those of `f̃(0, η)` (**`saQA_fN_disc`**), and they represent `G(η)` in the disc
charts (`fN_zero_rep`).

## Main results

* **`saQA_section_identification`**: for a point `x = (a, η)` of `O_q` with `a ≠ 0`, the disc
  blocks of `f̃(a, η)` represent `G(η)`; on the core of `Z_a` the glued map into `Q` is
  `w_a = exp_q ∘ η`; and at every point `c` of the core of `Z_a` with `χ(c) = 1`,
  `G(η)(c) = Γ(w_a(c), q)⁻¹ Γ_{w_a(c)→q} ∂̄_J(exp_q ∘ η)(c)`, the memoir's section at the constant
  map `q`, read in the chart at `q`, of the glued map on that part of `Z_a`.
* **`saQA_witness_nonconst`**: on `Q = ℝ²` with `J = ncAnyWit` at `q = 0`, the hypotheses hold
  together: data `N` with `N.D = J̃` and `u = 0`, a point of `O_q` with `a ≠ 0`, a point of the core
  of `Z_a` with `χ = 1`, and `J` takes two different values inside the ball on which `J̃ = J`.

## What these files leave open

* The neck blocks of `f̃(a, η)` carry `K_a` and `1 − π̂_a`; their reading as `⊕_a` and `⊖_a` of
  `∂̄_J(w_a)` on `Z_a` is not part of these files.
* `∂̄_J(w_a)` is taken on the core with the complex structure of `S`.  The surface `S_a` of
  `GWMemoir.NodeSaSphere` is `(S², j)` through `Ψ_a = M_{c(a)} ∘ Φ_a`, holomorphic by its chart
  expressions; carrying `∂̄_J` along `Ψ_a` is not part of these files.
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

section Ident

variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (J : AlmostComplexStructure E Q) (q : Q)

local notation "SE" => secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG (saQRadJ J q)
local notation "FN" => N.fN hsm G δ h0 hmono hA hδ hδ0 hG

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Q] [ChartedSpace E Q]
  [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma saQA_fst_aux {α β : Type} [AddCommGroup α] [AddCommGroup β] (p r s t : α × β)
    (hr : r.1 = 0) (hs : s.1 = 0) : (p + r + s + t).1 = (p + t).1 := by
  simp [hr, hs]

/-- **The disc blocks of `f̃(a, η)` at `a ≠ 0` are those of `f̃(0, η)`**: `K_a` and `1 − π̂_a`
act on the neck blocks only. -/
theorem saQA_fN_disc {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) (x : SE 0) :
    (FN (a, x)).1.1 = (FN ((0 : ℂ), x)).1.1 := by
  change ((fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG (a, x)).1 +
      (N.nS hsm G δ h0 hmono hA hδ hδ0 hG x).1).1 =
    ((fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ((0 : ℂ), x)).1 +
      (N.nS hsm G δ h0 hmono hA hδ hδ0 hG x).1).1
  rw [fGlue_of_ne N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0, filledOp_val, fGlue_zero]
  rw [one_smul]
  set w := (fibreBlocks A δ h0 hmono).incl 0 (glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
      (glTwist a) (glNodeX A) (glNodeY A) 0 x.1)
  set Θ := glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
    (glNodeY A) 0 ((crScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG 0 x).1 + w)
  have h1 : w.1 = 0 :=
    map_zero ((finPiSc fun _ : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E) =>
      Neck.scCylOff 2 δ h0 hmono).incl 0)
  have h2 : Θ.1 = 0 := rfl
  exact saQA_fst_aux _ _ _ _ h1 h2

/-- **The nonlinear section over `O_q` at `a ≠ 0`, on the core of `Z_a`**: for a point
`x = (a, η)` of `O_q` with `a ≠ 0`, the disc blocks of `f̃(a, η)` represent `G(η)`; on the core
of `Z_a` the glued map into `Q` is `exp_q ∘ η`; and where `χ = 1` on that core,
`G(η) = Γ(w_a, q)⁻¹ Γ_{w_a→q} ∂̄_J(exp_q ∘ η)`, read in the chart at `q`. -/
theorem saQA_section_identification (hND : N.D = saQExt J q) (hu : N.u = 0) (x : OQ)
    (ha : ((x.1 : OO) : (linFamDom SE) 0).1 ≠ 0) (D : nodeU_Disks) (β : ℝ → ℝ) :
    ∃ η : Section E twoSpheres, IsRep η ((x.1 : OO) : (linFamDom SE) 0).2.1 ∧
      NodeQSmall q η ∧
      (∀ i d k, (H.val (fDiscBlock (FN (x.1 : OO)).1 i d k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        formDiscRep A i d k (N.G η)) ∧
      (∀ c : nodeU_Core D, nodeQ_glued q D β ((x.1 : OO) : (linFamDom SE) 0).1 η (Sum.inl c) =
        nodeQ_glued0 q η c.1) ∧
      ∀ c : nodeU_Core D, N.chi c.1 = 1 → N.G η c.1 =
        Ring.inverse (complexPart (qJMat J q q)
          (qJMat J q (nodeQ_glued q D β ((x.1 : OO) : (linFamDom SE) 0).1 η (Sum.inl c)))
          (ContinuousLinearMap.id ℝ E)) ∘L
        (tangentCoordChange 𝓘(ℝ, E)
          (nodeQ_glued q D β ((x.1 : OO) : (linFamDom SE) 0).1 η (Sum.inl c)) q
          (nodeQ_glued q D β ((x.1 : OO) : (linFamDom SE) 0).1 η (Sum.inl c)) ∘L
          twoSpheres.dbar J (nodeQ_glued0 q η) c.1) := by
  obtain ⟨η, hc, hr, hη⟩ := saQ_exists_eta N hsm G δ h0 hmono hA hδ hδ0 hG J q x
  set e : (linFamDom SE) 0 := ((x.1 : OO) : (linFamDom SE) 0)
  have ha0 : ‖e.1‖ < glA0 hG :=
    (mem_saBU_of_mem_saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG x.1.2).trans_le (saA2_le_a0 hG)
  have hrep := N.fN_zero_rep hsm G δ h0 hmono hA hδ hδ0 hG hc e.2 hr
  have hdisc : (FN e).1.1 = (FN ((0 : ℂ), e.2)).1.1 :=
    saQA_fN_disc N hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 e.2
  refine ⟨η, hr, fun y => (hη y).trans (saQExtRad_lt J q), fun i d k => ?_, fun c => rfl,
    fun c hy => saQ_G_eq_dbar hND hu hη hy⟩
  have h := hrep.1 i d k
  unfold fDiscBlock at h ⊢
  rw [hdisc]
  exact h

end Ident

/-! ## The witness -/

/-- The witness structure `J = ncAnyWit` on `ℝ²` takes two different values, at `q = 0`, inside
the ball on which `J̃ = J`. -/
lemma saQA_ncAnyWit_nonconst :
    ∃ v : NcJR2, ‖v‖ < saQExtRad ncAnyWit.acs (0 : NcJR2) ∧
      ncAnyWit.acs.J v ≠ ncAnyWit.acs.J 0 ∧
      (saQExt ncAnyWit.acs (0 : NcJR2)).acs.J v ≠ (saQExt ncAnyWit.acs (0 : NcJR2)).acs.J 0 := by
  set ρ := saQExtRad ncAnyWit.acs (0 : NcJR2)
  have hρ : 0 < ρ := saQExtRad_pos _ _
  set v : NcJR2 := (ρ / 2) • EuclideanSpace.single 0 1
  have hv : ‖v‖ = ρ / 2 := by simp [v, norm_smul, abs_of_pos hρ]
  have hvρ : ‖v‖ < ρ := by rw [hv]; linarith
  have hne : ncAnyWit.acs.J v ≠ ncAnyWit.acs.J 0 := by
    rw [ncAnyWit_J, ncAnyWit_J, hv, norm_zero]
    exact ncJ_hyp_Jt_ne (ne_of_gt (by rw [zero_pow two_ne_zero]; positivity))
  have h0 : ‖(0 : NcJR2)‖ < ρ := by rw [norm_zero]; exact hρ
  refine ⟨v, hvρ, hne, ?_⟩
  rw [saQExt_J _ _ hvρ, saQExt_J _ _ h0, saQJq_model, saQJq_model]
  exact hne

/-- **Witness for the hypotheses at `a ≠ 0`, with `J` nonconstant in the chart**: on `Q = ℝ²` with
`J = ncAnyWit` at `q = 0`, there are an atlas, gluing data and data `N` with `N.D = J̃` and
`u = 0`, a point of `O_q` with `a ≠ 0`, and a point `c` of the core of `Z_a` with `χ(c) = 1`;
`J` takes two different values inside the ball on which `J̃ = J`. -/
theorem saQA_witness_nonconst :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (N : NcNodeData NcJR2 A)
      (x : saNlOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
        nodeWeights_spec.2.2 nodeWeights_spec.1 hG (saQRadJ ncAnyWit.acs (0 : NcJR2)))
      (c : nodeU_Core nodeU_stdDisks),
      N.D = saQExt ncAnyWit.acs (0 : NcJR2) ∧ N.u = 0 ∧
      (((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1 ≠ 0) ∧
      N.chi c.1 = 1 ∧
      ∃ v : NcJR2, ‖v‖ < saQExtRad ncAnyWit.acs (0 : NcJR2) ∧
        ncAnyWit.acs.J v ≠ ncAnyWit.acs.J 0 ∧ N.D.acs.J v ≠ N.D.acs.J 0 := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := NcJR2) (0 : NcJR2)
  obtain ⟨N, hND, hu0, -, -⟩ :=
    NcNodeData.nreg_exists_ncNodeData hA (saQExt ncAnyWit.acs (0 : NcJR2)) ncNodeE
  have hchi : N.chi NcNodeData.y0 = 1 := by
    by_contra h
    exact ncNodeE_ne (hu0.symm.trans (N.u_zero _ h))
  set a₀ : ℂ := ((saA2 hG / 2 : ℝ) : ℂ)
  have hpos := saA2_pos hG
  have ha₀ : ‖a₀‖ = saA2 hG / 2 := by
    simp only [a₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hpos)]
  have ha₀0 : a₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at ha₀; linarith
  set SE := secScN N.withZero.D.acs hsm G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
  have hO : ((a₀, 0) : (linFamDom SE) 0) ∈ saO N.withZero.D.acs hsm G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG :=
    (mem_saO_iff _ hsm G _ _ _ hA _ _ hG _).2 ⟨by
      change ‖a₀‖ < saA2 hG
      rw [ha₀]; linarith, map_zero _⟩
  let x : saNlOr N.withZero hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG (saQRadJ ncAnyWit.acs (0 : NcJR2)) :=
    ⟨⟨(a₀, 0), hO⟩, by
      change ‖(0 : SE 0)‖ < _
      rw [norm_zero]; exact saQRadJ_pos _ _⟩
  let c : nodeU_Core nodeU_stdDisks :=
    ⟨NcNodeData.y0, (nodeSa_mem_Dx _).not.2 nodeSa_not_disc_neg, nodeSa_inl_not_mem_Dy _⟩
  obtain ⟨v, hv, hne, hne'⟩ := saQA_ncAnyWit_nonconst
  exact ⟨A, hsm, G, hA, hG, N.withZero, x, c, hND, rfl, ha₀0, hchi, v, hv, hne, hND ▸ hne'⟩

end GWMemoir
