import GWMemoir.P1Mob4
import GWMemoir.P1Mob6
import GWMemoir.P1BunW3

/-!
# The zeros of the nodal summands are holomorphic

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.3 (p. 8: `∂̄_J u`) and
Theorem 1.12 (p. 9: the section `∂̄_J` vanishes exactly at the holomorphic objects), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On the charts `T_j` at `D₁₂₃` and the corner charts `C_{s,j}`, over the gluing parameter `0`, the
object at a zero of the section is `Φ ∘ exp_c(η)` on a tree of spheres; it is holomorphic off the
nodal points (`GWMemoir.g5_eq_zero_of_far`) and continuous, so by Riemann's removable singularity
theorem it is holomorphic at the nodal points too, with no continuity of its `∂̄_J`
(`GWMemoir.p1mob6_dbar_rem`):

* `p1mob7_dbar_signPt`: the removable singularity at `±e₂`;
* **`p1mob7_tree_dbar`**: a continuous map of a tree of spheres into `S²`, differentiable with
  `∂̄_{jStd} = 0` off the nodal points, has `∂̄_{jStd} = 0`;
* **`p1mob7_dbar_of_ntN_zero`**: `ntN C hcap y = 0` gives a holomorphic `Φ ∘ exp_c(η_y)` on any tree
  chart (`GWMemoir.p1bw_dbar_of_ntN_zero` with no continuity of `∂̄`);
* **`p1mob7T_hz1`**, **`p1mob7C_hz1`**: at a zero of `p1bcTg`, `p1bcCg` the object is holomorphic
  (the fields `hz1T`, `hz1C` of `P1GBNodalTC` with no continuity of `∂̄`; for `C_{s,j}` under
  `P1BWCGlued`);
* **`p1mob7_hol`**: `P1Mob4Hol` for the nodal data `p1bwNodal` (a point of the solution set on a
  nodal summand is a zero of the section of its chart, `p1inp_zero_iff`; then `p1mob6_hz1`,
  `p1mob7T_hz1`, `p1mob7C_hz1`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The removable singularity on a tree of spheres -/

/-- **`∂̄_{jStd}` at a removable singularity at `±e₂`**: a map `h : S² → S²`, continuous at
`ntSignPt b`, differentiable with `∂̄_{jStd} h = 0` at every point near `ntSignPt b` other than
`ntSignPt b`, has `∂̄_{jStd} h (ntSignPt b) = 0`. -/
theorem p1mob7_dbar_signPt (b : Bool) {h : S2 → S2} (hc : ContinuousAt h (ntSignPt b))
    (hd : ∀ᶠ y in 𝓝 (ntSignPt b), y ≠ ntSignPt b →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y ∧ sphere3.dbar jStd h y = 0) :
    sphere3.dbar jStd h (ntSignPt b) = 0 := by
  cases b
  · exact p1mob6_dbar_rem (s := 1) (by norm_num) (ntSgnHol_mem_source false)
      (ntSgnHol_signPt false) hc hd
  · exact p1mob6_dbar_rem (s := -1) (by norm_num) (ntSgnHol_mem_source true)
      (ntSgnHol_signPt true) hc hd

/-- **A map of a tree of spheres holomorphic off the nodal points is holomorphic**: a continuous
`u : T.X.S → S²`, differentiable with `∂̄_{jStd} u = 0` at every point off the nodal points, has
`∂̄_{jStd} u = 0` (the nodal points of a component are among `±e₂`,
`GWMemoir.SphTree.nodal_on_comp`, and are removable singularities, `p1mob7_dbar_signPt`). -/
theorem p1mob7_tree_dbar {m : ℕ} {T : SphTree m} {u : T.X.S → S2} (hcont : Continuous u)
    (hoff : ∀ y, y ∉ T.X.nodalPts →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y ∧ T.X.dbar jStd u y = 0) :
    T.X.dbar jStd u = 0 := by
  funext y
  by_cases hy : y ∈ T.X.nodalPts
  · obtain ⟨⟨v, b⟩, rfl⟩ := T.exists_endPt_of_nodal hy
    change T.X.dbar jStd u (NTSph.comp T.k v (ntSignPt b)) = 0
    rw [ntFi_dbar_comp]
    refine p1mob7_dbar_signPt b (hcont.comp (NTSph.continuous_comp _ v)).continuousAt ?_
    have hne : ntSignPt b ∈ ({ntSignPt (!b)} : Set S2)ᶜ := fun e =>
      absurd (ntSignPt_injective e) (by cases b <;> decide)
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with z hz hzb
    have hzn : NTSph.comp T.k v z ∉ T.X.nodalPts := fun hn => by
      have hz' : z ≠ ntSignPt (!b) := hz
      rcases T.nodal_on_comp hn with e | e <;> cases b
      · exact hz' e
      · exact hzb e
      · exact hzb e
      · exact hz' e
    obtain ⟨hd, hdb⟩ := hoff _ hzn
    exact ⟨(NTSph.mdifferentiableAt_comp_iff T.k v u z).1 hd, by rw [← ntFi_dbar_comp]; exact hdb⟩
  · exact (hoff y hy).2

/-- **`ntN C hcap y = 0` gives a holomorphic map `Φ ∘ exp_c(η_y)`**, under `NTZeroHypO` and
`P1nzSmall`, with no continuity of its `∂̄`: off the nodal points by
`GWMemoir.g5_eq_zero_of_far`, at the nodal points by `p1mob7_tree_dbar`. -/
theorem p1mob7_dbar_of_ntN_zero {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
    (hcap : NTNodeDiscs c) {y : (ntEuSc C) 0} (H : NTZeroHypO C hcap y)
    (hsm : P1nzSmall C.L C.ntAtlas (ntKEta C y)) (Φ : HolAutS2) (hN : ntN C hcap y = 0) :
    T.X.dbar jStd (Φ.φ ∘ ntExp c C.L (ntKEta C y)) = 0 := by
  have hrep := H.rep
  rw [hN] at hrep
  have hf : ∀ σ : ℝ, _ := fun σ => g5_eq_zero_of_far C H.unit H.c1 hrep (ntFi_isFar_zero σ)
  set u := Φ.φ ∘ ntExp c C.L (ntKEta C y) with hu
  have hz : ∀ y' : T.X.S, T.X.dbar jStd (ntExp c C.L (ntKEta C y)) y' = 0 →
      T.X.dbar jStd u y' = 0 := fun y' h' =>
    (p1nc_dbar_aut_eq_zero_iff T.X Φ _ y').2 h'
  obtain ⟨hcS, -, hrepS, -⟩ := ntKEta_spec C y
  have hcont : Continuous u := by
    have h1 : Continuous fun y' => id (ntExp c C.L (ntKEta C y) y') :=
      ntoc_continuous C C.L (M := id) contMDiff_id hcS hsm
    exact Φ.smooth_φ.continuous.comp h1
  refine p1mob7_tree_dbar hcont fun y' hy' => ⟨?_, ?_⟩
  · exact (ntoc_contMDiffAt C C.L Φ.smooth_φ hcS hrepS hsm hy').mdifferentiableAt (by norm_num)
  · rcases C.A.cover y' with ⟨i, p, hp, rfl⟩ | ⟨o, rfl | ⟨p, hp, rfl⟩⟩
    · exact hz _ ((hf 0).1 i p hp)
    · exact absurd (C.A.node_nodal o) hy'
    · exact hz _ ((hf (p.1 + 1)).2 o p hp (by linarith))

/-! ## 2. The charts `T_j` -/

section T

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (TF : P1GBTFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The second direction over `a = 0` with no continuity of `∂̄`**: on the points of `T_j`
with `a = 0` and `‖η‖ < p1bzRad D.CT`, at a zero of `p1bcTg` the object is holomorphic. -/
theorem p1mob7T_hz1_zero (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ = 0) (hr : ‖x.down.1.2‖ < p1bwTRad TF)
    (h : p1bcTg TF In h322 j x = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0 := by
  obtain ⟨H, hsm, -⟩ := p1bzRad_spec D.CT TF.hL p1bwT_hs0 hr
  have hN : ntN D.CT ntNodeDiscs_centre2 x.down.1.2 = 0 := by
    have h0 := (p1bwT_g_iff TF In h322 j x).1 h
    rw [p1bwT_pr_zero In h322 j x ha0, ntFillG_zero] at h0
    exact h0
  rw [p1bwT_obj_dbar_zero TF In h322 j x ha0]
  exact p1mob7_dbar_of_ntN_zero D.CT ntNodeDiscs_centre2 H hsm _ hN

variable {TF} in
/-- **The field `hz1T` of `P1GBNodalTC` with no continuity of `∂̄`**: for radii
`rT j ≤ p1bzRad D.CT`, at a zero of `p1bcTg` the object is holomorphic. -/
theorem p1mob7T_hz1 (hrT : ∀ j, D.rT j ≤ p1bwTRad TF) (j : Fin nT)
    (x : (p1gbΨ D In h322 (.T j)).O) (h : p1bcTg TF In h322 j x = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0 := by
  have hr := (p1bwT_mem In h322 j x).2.2.trans_le (hrT j)
  by_cases ha0 : x.down.1.1.2 p1nbJ = 0
  · exact p1mob7T_hz1_zero TF In h322 j x ha0 hr h
  · exact (p1bwT_zero_iff_ne TF In h322 j x ha0 (p1bwT_eta_smooth_of_zero TF In h322 j x h)
      hr).2 h

end T

/-! ## 3. The corner charts `C_{s,j}` -/

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The second direction over `a₁ = a₂ = 0` with no continuity of `∂̄`**: on the points of
`C_{s,j}` with `a₁ = a₂ = 0` and `‖η‖ < p1bwRad D.CC`, at a zero of `p1bcCg` the object is
holomorphic. -/
theorem p1mob7C_hz1_zero (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h0 : x.down.1.1 = 0) (hr : ‖x.down.1.2‖ < p1bwCRad D) (h : p1bcCg CF In h322 s j x = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 := by
  obtain ⟨H, hsm⟩ := p1bwRad_spec D.CC ntNodeDiscs_centre3 p1bcC_capBall hr
  have hN : ntN D.CC ntNodeDiscs_centre3 x.down.1.2 = 0 := by
    have h' := (p1bwC_g_iff CF In h322 s j x).1 h
    rw [p1bwC_L_zero In h322 s j x h0, ntFillG_zero] at h'
    exact h'
  rw [p1bwC_obj_dbar_zero In h322 s j x (congrArg Prod.fst h0) (congrArg Prod.snd h0)]
  exact p1mob7_dbar_of_ntN_zero D.CC ntNodeDiscs_centre3 H hsm _ hN

variable {CF} in
/-- **The field `hz1C` of `P1GBNodalTC` with no continuity of `∂̄`**: for radii
`rC s j ≤ p1bwRad D.CC` and under `P1BWCGlued`, at a zero of `p1bcCg` the object is
holomorphic. -/
theorem p1mob7C_hz1 (hrC : ∀ s j, D.rC s j ≤ p1bwCRad D) (hgl : P1BWCGlued CF In h322)
    (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h : p1bcCg CF In h322 s j x = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 := by
  have hr := (p1bwC_norm_lt In h322 s j x).trans_le (hrC s j)
  by_cases h0 : x.down.1.1 = 0
  · exact p1mob7C_hz1_zero CF In h322 s j x h0 hr h
  · exact (hgl s j x h0).2 (p1bwC_eta_smooth_of_zero CF In h322 s j x h) h

end C

/-! ## 4. `P1Mob4Hol` for the nodal data `p1bwNodal` -/

section Hol

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  {CF : P1GBCFit D} (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bwCRad D) (hgl : P1BWCGlued CF In h322)

/-- **The zeros of the section of a nodal chart are holomorphic** for the nodal data
`p1bwNodal` (`p1mob6_hz1`, `p1mob7T_hz1`, `p1mob7C_hz1`). -/
theorem p1mob7_hz1 (i : P1GIdx nN nT nC) (hi : i ≠ .sm) (x : (p1gbΨ D In h322 i).O)
    (h : (p1bwNodal In h322 hrN hrT hrC hgl).g i x = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).dbar jStd = 0 := by
  cases i with
  | sm => exact absurd rfl hi
  | N s j => exact p1mob6_hz1 In h322 hrN s j x h
  | T j => exact p1mob7T_hz1 In h322 hrT j x h
  | C s j => exact p1mob7C_hz1 In h322 hrC hgl s j x h

/-- **`P1Mob4Hol` for the nodal data `p1bwNodal`**: the objects of the zeros of the nodal
summands are holomorphic.  A point of the solution set on a nodal summand is a zero of the
section of its chart (`p1inp_zero_iff`), whose object is holomorphic (`p1mob7_hz1`). -/
theorem p1mob7_hol
    (hT : P1GBTrans D In h322 (p1gbAllB (p1bwNodal In h322 hrN hrT hrC hgl))
      (p1gbAllG (p1bwNodal In h322 hrN hrT hrC hgl))) (k' : ℕ) (δ' : ℝ) :
    P1Mob4Hol D In h322 (p1bwNodal In h322 hrN hrT hrC hgl) hT k' δ' := by
  rintro ⟨⟨i⟩, x⟩ hz hi
  have hg := (p1inp_zero_iff D In h322 (p1bwNodal In h322 hrN hrT hrC hgl) hT k' δ' _).1 hz
  have hd : ((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).dbar jStd = 0 := by
    cases i with
    | sm => exact absurd rfl hi
    | N s j => exact p1mob7_hz1 In h322 hrN hrT hrC hgl (.N s j) hi x hg
    | T j => exact p1mob7_hz1 In h322 hrN hrT hrC hgl (.T j) hi x hg
    | C s j => exact p1mob7_hz1 In h322 hrN hrT hrC hgl (.C s j) hi x hg
  exact fun y => congrFun hd y

end Hol

end GWMemoir
