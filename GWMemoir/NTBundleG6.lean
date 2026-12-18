import GWMemoir.NTBundleG6Norm
import GWMemoir.NTBundleG5Id

/-!
# A zero of the filled section over `a ≠ 0` with the identity as glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) and Propositions 4.7,
4.23 (the zeros of the filled section of a chart on a tree of spheres), for Theorem 1.12 on
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On a chart `C` on `sphTree2` with local addition `p1NLoc` and necks `s₀ = 1`, under `NTCapBall`:
for every `M` there is a point `p = (a, x)` of `O` with `a ≠ 0`, `‖a‖ < 1/2`, `R(a) > M`,

* `x = g6X` a smooth point of `E_c` (`GWMemoir.NTBundleG6Blk`) with `π_a x = x`
  (`GWMemoir.NTBundleG6Anti`) and `‖x‖` small (`GWMemoir.NTBundleG6Norm`);
* the glued map `⊕_a exp_u(η_x)` equal to the identity of `S²` (`g6_gl_id`);
* `f′(a, x) = 0` (with `eⱼ = ntcE C`), by `nt_fillG_zero_iff_glued_sphTree2_smoothO` and
  `∂̄_{jStd}(id) = 0`.

**`g6_fillG_zero`** states this; **`g6_fillG_zero_sat`** gives a chart on which its hypotheses
hold, so the zero set of `f′` over `a ≠ 0` is nonempty there.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength isCutoff_stdCutoff)

variable (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2)

/-- **The map of the chart over `a` at `x = g6X` is holomorphic.** -/
theorem g6_dbar_zero (s : Fin 3) (c : p1Conf3) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (hR : G6Far C (glLength a)) :
    (p1NDomSa s a ha0 ha).dbar jStd (p1NMapSa p1NLoc c Neck.stdCutoff a
      (ntKEta C (g6X C isCutoff_stdCutoff hR (nodeSa_c_ne_zero a)))) = 0 := by
  rw [g6_kEta]
  have hid := g6_gl_id isCutoff_stdCutoff ha0 ha
  refine (p1NMapSa_dbar_zero_iff_gl ha0 ha p1NLoc s c Neck.stdCutoff
    (g6Eta Neck.stdCutoff a) fun y => ?_).2 ?_
  · rw [hid]; exact mdifferentiableAt_id
  · rw [hid]; exact g5_dbar_sphere3_id

/-- **A zero of the filled section over `a ≠ 0`**: on a chart on `sphTree2` with local addition
`p1NLoc` and necks `s₀ = 1`, under `NTCapBall`, for every `M` there is `p = (a, x)` in `O` with
`‖a‖ < a₁`, `π_a x = x`, `x` a smooth point of `E_c`, `x = g6X` over `a`, `a ≠ 0`, `‖a‖ < 1/2`,
`R(a) > M`, the glued map of `η_x` equal to `id`, and `f′(a, x) = 0` (with `eⱼ = ntcE C`). -/
theorem g6_fillG_zero (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
    (hb : NTCapBall C (ntPtdRad C hcap)) (M : ℝ) :
    ∃ p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0,
      p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap} ∧
      ‖p.1‖ < ntSpA1 C ∧ ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 ∧
      p.2 ∈ (ntEuSc C).smooth ∧ p.1 p1nbJ ≠ 0 ∧ ‖p.1 p1nbJ‖ < 1 / 2 ∧
      M < glLength (p.1 p1nbJ) ∧
      (∃ hR : G6Far C (glLength (p.1 p1nbJ)),
        p.2 = g6X C isCutoff_stdCutoff hR (nodeSa_c_ne_zero (p.1 p1nbJ))) ∧
      p1NGl Neck.stdCutoff (p.1 p1nbJ) (p1NPre p1NLoc (ntKEta C p.2)) = id ∧
      ntFillG C hcap (fun _ => ntcE C) p = 0 := by
  obtain ⟨R₀, r₀, hr₀, hiff⟩ := nt_fillG_zero_iff_glued_sphTree2_smoothO C hcap hL hs0 hb
  obtain ⟨R₁, hR₁⟩ := exists_g6Far C
  obtain ⟨R₂, hR₂4, hsmall⟩ := g6W_small C isCutoff_stdCutoff hs0
    (lt_min hr₀ (ntPtdRad_pos C hcap))
  obtain ⟨q, hq, hqa, -, hq0, hqR, -⟩ :=
    ntg1_core_point C hcap (max (max M R₀) (max (max R₁ R₂) 10))
  set a := q.1 p1nbJ with hadef
  have ha0 : a ≠ 0 := hq0 p1nbJ
  have hRa := hqR p1nbJ
  have hRM : M < glLength a := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hRa
  have hR0 : R₀ < glLength a := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hRa
  have hRa' : max (max R₁ R₂) 10 < glLength a := lt_of_le_of_lt (le_max_right _ _) hRa
  have hR1 : R₁ ≤ glLength a := by
    have := le_trans (le_max_left R₁ R₂) (le_max_left _ (10 : ℝ)); linarith
  have hR2 : R₂ ≤ glLength a := by
    have := le_trans (le_max_right R₁ R₂) (le_max_left _ (10 : ℝ)); linarith
  have hR10 : 10 < glLength a := lt_of_le_of_lt (le_max_right _ _) hRa'
  have ha : ‖a‖ < 1 / 2 := g3t_norm_lt_half ha0 hR10
  have hR : G6Far C (glLength a) := hR₁ _ hR1
  have hq1 : q.1 = fun _ => a := funext fun j => by rw [p1nb_fin_eq j]
  set x := g6X C isCutoff_stdCutoff hR (nodeSa_c_ne_zero a) with hxdef
  have hx : ‖x‖ < min r₀ (ntPtdRad C hcap) := hsmall a hR2 hR
  have hpa : ‖(fun _ : Fin sphTree2.k => a)‖ < ntSpA1 C := hq1 ▸ hqa
  have hproj : ntProj C isCutoff_stdCutoff (fun _ => a) x = x :=
    g6_proj C hs0 ha0 (by linarith) hR hpa
  set p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0 := (q.1, x) with hpdef
  have hp : p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap} :=
    ⟨hq.1, hx.trans_le (min_le_right _ _)⟩
  have hsm : p.2 ∈ (ntEuSc C).smooth := g6X_smooth C isCutoff_stdCutoff hR _
  have hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 := by
    change ntProj C isCutoff_stdCutoff q.1 x = x
    rw [hq1]; exact hproj
  have hgl : p1NGl Neck.stdCutoff a (p1NPre p1NLoc (ntKEta C x)) = id := by
    rw [hxdef, g6_kEta]; exact g6_gl_id isCutoff_stdCutoff ha0 ha
  refine ⟨p, hp, hqa, hO, hsm, ha0, ha, hRM, ⟨hR, rfl⟩, hgl, ?_⟩
  exact (hiff p hp hqa hO hsm (hx.trans_le (min_le_left _ _)) ha0 ha hR0 0 p1cfZ).1
    (g6_dbar_zero C 0 p1cfZ ha0 ha hR)

omit hcap in
/-- **The zero set over `a ≠ 0` is nonempty**: on a chart of `p1nb_exists_chart` (as in
`nt_fillG_zero_iff_glued_sphTree2_smoothO_sat`), for every `M` there is a point `(a, x)` of `O`
with `a ≠ 0`, `R(a) > M`, `π_a x = x`, `x` smooth, glued map `id`, and `f′(a, x) = 0`. -/
theorem g6_fillG_zero_sat :
    ∃ (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2), C.L = p1NLoc ∧
      (∀ o, C.A.s0 o = 1) ∧ NTCapBall C (ntPtdRad C hcap) ∧ ∀ M : ℝ,
        ∃ p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0,
          p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap} ∧
          ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 ∧ p.2 ∈ (ntEuSc C).smooth ∧
          p.1 p1nbJ ≠ 0 ∧ M < glLength (p.1 p1nbJ) ∧
          p1NGl Neck.stdCutoff (p.1 p1nbJ) (p1NPre p1NLoc (ntKEta C p.2)) = id ∧
          ntFillG C hcap (fun _ => ntcE C) p = 0 := by
  obtain ⟨C, hcap, hL, hs0, hb, -⟩ := nt_fillG_zero_iff_glued_sphTree2_smoothO_sat
  refine ⟨C, hcap, hL, hs0, hb, fun M => ?_⟩
  obtain ⟨p, h1, -, h3, h4, h5, -, h7, -, h9, h10⟩ := g6_fillG_zero C hcap hL hs0 hb M
  exact ⟨p, h1, h3, h4, h5, h7, h9, h10⟩

end GWMemoir
