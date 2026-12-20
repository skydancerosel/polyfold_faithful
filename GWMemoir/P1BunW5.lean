import GWMemoir.P1BunW4
import GWMemoir.P1BunW6
import GWMemoir.P1BunW7
import GWMemoir.P1CornerUnif

/-!
# The neck readings of a chart on `chain3` and the condition `NTGlHolMid` at one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Propositions 4.7, 4.23 (pp. 102–118), on a chart `C : NTChart chain3 ntCentre3` of the chain of
three spheres (main sphere `A`, ghosts `B`, `C`), local addition `p1NLoc`, necks of length
`s₀ = 1`, with `eⱼ = ntcE C`.

At the node `j` the glued neck reads the section `ζⱼ = ntcZeta C j x = ntcF ∘ c.fold + χ₄ⱼ Γ η_x`.
Its glued reading `ntcGlRd` on `[1, R - 1] × ℝ` is the reading of the convex combination
`nodeSec_G β a f` of Theorem 2.49 for the pair `f` of the readings of `ζⱼ` on the two necks of `j`
(`p1bw5_glRd_eq`), and `p1bw4GlHolMidJ` at `j` is the Cauchy–Riemann equation of that reading.

## On any tree chart

* `p1bw5_chi4_neckX`, `p1bw5_chi4_neckY`, `p1bw5_chi4_node`: `χ₄ⱼ = 1` on the two necks of `j`
  (`s ≥ s₀`) and at the nodal points of `j`;
* `p1bw5_zeta_node`: `ζⱼ` takes the same value at the two nodal points of `j`;
* **`p1bw5_glRd_eq`**, `p1bw5_glRd_ev`: the glued reading of `ζⱼ` is
  `e_l*(F) - e_l*(ζⱼ(x_j))`, `F(s, t) = nodeSec_G β a f (χ⁻¹(e^{-2π(s + 1 + it)}))`;
* `p1bw5_glHolMidJ_iff_cr`: `p1bw4GlHolMidJ` at `j` is the coordinate Cauchy–Riemann equation of
  the glued readings, when these are smooth on the strip;
* **`p1bw5_glHolMidJ_iff`**: with `s₁ = 1`, `p1bw4GlHolMidJ` at `j` is
  `∂_s F + J₀ ∂_t F = 0` on `(1, R - 1) × (0, 1)`, for `F` smooth on the strip.

## On `chain3`

* `p1bw5_zeta_main`, `p1bw5_zeta_ghost`: `ζⱼ` on the main sphere near `e₂` is `φ + Γ η_A`, on the
  ghosts it is `η`;
* `p1bw5_zetaX0`, `p1bw5_zetaY0`: at the main–ghost node `ζ₀ = φ ∘ p1cgW1 u` on both necks;
  `p1bw5_zetaX1`, `p1bw5_zetaY1`: at the ghost–ghost node `ζ₁ = φ ∘ p1cgW2 u` on both necks,
  `u = exp_c(η_x)`;
* **`p1bw5_glHolMid0_iff`**, **`p1bw5_glHolMid1_iff`**: `p1bw4GlHolMidJ` at the node `p1ccrMG`
  (resp. `p1ccrGG`) is the Cauchy–Riemann equation of `p1bw6F β a (p1cgW1 u)` (resp.
  `p1bw6F β a (p1cgW2 u)`) on `(1, R - 1) × (0, 1)`, when this reading is smooth on the strip;
* `p1bw5_sat`: on a corner chart, at a point `(a, 0)` with `a = (1/5, 1/5)`, the hypotheses of
  both statements hold.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "NN" => Fin (Module.finrank ℝ E2)

/-! ## 1. On any tree chart -/

section Gen

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **`χ₄ⱼ = 1` on the first neck of `j`** (`s ≥ s₀`). -/
lemma p1bw5_chi4_neckX (j : Fin T.k) (q : ℝ × ℝ) (hq : C.A.s0 (ntNodeX C.A j) ≤ q.1) :
    ntNChi4 T j (T.X.polar (C.A.hol (ntNodeX C.A j)) q) = 1 := by
  obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 _ (ntNodeX_spec C.A j) q hq
  rw [ntNChi4, ntNodeCut_of_cap (by norm_num) (by norm_num) (by norm_num) j ⟨z, hh, hz.symm⟩]
  exact if_pos ((ntIsEnd_ends_iff j j false).2 rfl)

/-- **`χ₄ⱼ = 1` on the second neck of `j`** (`s ≥ s₀`). -/
lemma p1bw5_chi4_neckY (j : Fin T.k) (q : ℝ × ℝ) (hq : C.A.s0 (ntNodeY C.A j) ≤ q.1) :
    ntNChi4 T j (T.X.polar (C.A.hol (ntNodeY C.A j)) q) = 1 := by
  obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 _ (ntNodeY_spec C.A j) q hq
  rw [ntNChi4, ntNodeCut_of_cap (by norm_num) (by norm_num) (by norm_num) j ⟨z, hh, hz.symm⟩]
  exact if_pos ((ntIsEnd_ends_iff j j true).2 rfl)

omit C in
/-- **`χ₄ⱼ = 1` at the nodal points of `j`.** -/
lemma p1bw5_chi4_node (j : Fin T.k) (b : Bool) :
    ntNChi4 T j (T.endPt (bif b then (T.ends j).2 else (T.ends j).1)) = 1 := by
  rw [ntNChi4, ntNodeCut_endPt (by norm_num) (by norm_num) (by norm_num) j,
    if_pos ((ntIsEnd_ends_iff j j b).2 rfl)]

/-- The two nodal points of `j` form a node. -/
lemma p1bw5_node_mem (j : Fin T.k) :
    s(C.A.node (ntNodeX C.A j), C.A.node (ntNodeY C.A j)) ∈ T.X.nodes := by
  rw [ntNodeX_spec, ntNodeY_spec]
  exact ⟨j, rfl⟩

/-- **`ζⱼ` takes the same value at the two nodal points of `j`.** -/
lemma p1bw5_zeta_node (j : Fin T.k) (x : (ntEuSc C) 0) :
    ntcZeta C j x (C.A.node (ntNodeX C.A j)) = ntcZeta C j x (C.A.node (ntNodeY C.A j)) := by
  have hnd := p1bw5_node_mem C j
  have h1 := ntcSec_matching c _ _ hnd
  have hχ : ntNChi4 T j (C.A.node (ntNodeX C.A j)) = ntNChi4 T j (C.A.node (ntNodeY C.A j)) :=
    ntNodeCut_matching (by norm_num) (by norm_num) (by norm_num) j hnd
  simp only [ntcZeta, Pi.add_apply, ntDown]
  rw [h1, hχ, c.fold_matching hnd, (ntKEta_spec C x).2.1 _ _ hnd]

variable {C}

/-- **The glued reading of `ζⱼ` on `[1, R - 1] × ℝ`**: if `ζⱼ` reads `f ∘ inl ∘ χ⁻¹ ∘ e` on the
first neck of `j` and `f ∘ inr ∘ χ⁻¹ ∘ e` on the second (`e(q) = e^{-2π(q₁ + i q₂)}`, `q₁ ≥ 1`),
then its glued reading is `e_l*(F) - e_l*(ζⱼ(x_j))`, `F` the reading of `nodeSec_G β a f` in the
neck. -/
lemma p1bw5_glRd_eq {j : Fin T.k} {x : (ntEuSc C) 0} {f : twoSpheres.S → E2}
    (hsX : C.A.s0 (ntNodeX C.A j) = 1) (hsY : C.A.s0 (ntNodeY C.A j) = 1)
    (hX : ∀ q : ℝ × ℝ, 1 ≤ q.1 → ntcZeta C j x (T.X.polar (C.A.hol (ntNodeX C.A j)) q) =
      f (Sum.inl (nodeU_chart.symm (expPolar q))))
    (hY : ∀ q : ℝ × ℝ, 1 ≤ q.1 → ntcZeta C j x (T.X.polar (C.A.hol (ntNodeY C.A j)) q) =
      f (Sum.inr (nodeU_chart.symm (expPolar q))))
    {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (l : NN) {y : ℝ × ℝ} (h1 : 1 ≤ y.1)
    (h2 : y.1 ≤ glLength a - 1) :
    ntcGlRd C (glLength a) (glTwist a) (ntNodeX C.A j) (ntNodeY C.A j) (ntcZeta C j x) l y =
      crd l (nodeSec_G Neck.stdCutoff a f (nodeU_chart.symm (expPolar (y.1 + 1, y.2)))) -
        crd l (ntcZeta C j x (C.A.node (ntNodeX C.A j))) := by
  set R := glLength a
  set ϑ := glTwist a
  simp only [ntcGlRd]
  rw [ntc_neckRep_rfT, neckRep_const, neckRep_const]
  simp only [vPolar, hsX, hsY]
  have e1 : Real.smoothTransition y.1 = 1 := Real.smoothTransition.one_of_one_le h1
  have e2 : Real.smoothTransition (R - y.1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [e1, e2, one_mul, one_mul, hX (y.1 + 1, y.2) (by simp; linarith),
    hY (R - y.1 + 1, ϑ - y.2) (by simp; linarith), ← p1bw5_zeta_node C j x]
  have hG := t4fz_G_ep isCutoff_stdCutoff ha0 ha f (s := y.1) ⟨by linarith, by linarith⟩ y.2
  rw [hG, saQW_gv]
  have eY : ((-(y.1 - R) + 1, -(y.2 - ϑ)) : ℝ × ℝ) = (R - y.1 + 1, ϑ - y.2) :=
    Prod.ext (by ring) (by ring)
  have pX : ∀ q, twoSpheres.polar (nodeChart (Sum.inl (pt 2))) q =
      Sum.inl (nodeU_chart.symm (expPolar q)) := fun _ => rfl
  have pY : ∀ q, twoSpheres.polar (nodeChart (Sum.inr (pt 2))) q =
      Sum.inr (nodeU_chart.symm (expPolar q)) := fun _ => rfl
  rw [eY, pX, pY]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The strip `1 < s < R - 1`. -/
lemma p1bw5_isOpen_strip (R : ℝ) : IsOpen {y : ℝ × ℝ | y.1 ∈ Ioo 1 (R - 1)} :=
  isOpen_Ioo.preimage continuous_fst

/-- The glued reading of `ζⱼ`, near a point of the open strip. -/
lemma p1bw5_glRd_ev {j : Fin T.k} {x : (ntEuSc C) 0} {f : twoSpheres.S → E2}
    (hsX : C.A.s0 (ntNodeX C.A j) = 1) (hsY : C.A.s0 (ntNodeY C.A j) = 1)
    (hX : ∀ q : ℝ × ℝ, 1 ≤ q.1 → ntcZeta C j x (T.X.polar (C.A.hol (ntNodeX C.A j)) q) =
      f (Sum.inl (nodeU_chart.symm (expPolar q))))
    (hY : ∀ q : ℝ × ℝ, 1 ≤ q.1 → ntcZeta C j x (T.X.polar (C.A.hol (ntNodeY C.A j)) q) =
      f (Sum.inr (nodeU_chart.symm (expPolar q))))
    {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (l : NN) {y : ℝ × ℝ}
    (hy : y.1 ∈ Ioo 1 (glLength a - 1)) :
    ntcGlRd C (glLength a) (glTwist a) (ntNodeX C.A j) (ntNodeY C.A j) (ntcZeta C j x) l =ᶠ[𝓝 y]
      fun y => crd l (nodeSec_G Neck.stdCutoff a f (nodeU_chart.symm (expPolar (y.1 + 1, y.2)))) -
        crd l (ntcZeta C j x (C.A.node (ntNodeX C.A j))) := by
  filter_upwards [(p1bw5_isOpen_strip (glLength a)).mem_nhds hy] with z hz
  exact p1bw5_glRd_eq hsX hsY hX hY ha0 ha l hz.1.le hz.2.le

variable (C) in
/-- **`p1bw4GlHolMidJ` at `j` is the coordinate Cauchy–Riemann equation of the glued readings**
of `ζⱼ` on `(s₁, R_j - s₁) × (0, 1)`, when these are smooth on the strip. -/
theorem p1bw5_glHolMidJ_iff_cr {p : (parDom (Fin T.k → ℂ) (ntEuSc C)) 0} {s₁ : ℝ}
    (j : Fin T.k) (hs : s₁ < glLength (p.1 j) - s₁)
    (hF : ∀ l, ContDiffOn ℝ ∞ (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j)) (ntNodeX C.A j)
      (ntNodeY C.A j) (ntcZeta C j p.2) l) {x | x.1 ∈ Ioo s₁ (glLength (p.1 j) - s₁)}) :
    p1bw4GlHolMidJ C (fun _ => ntcE C) p s₁ j ↔ ∀ k (x : ℝ × ℝ),
      x.1 ∈ Ioo s₁ (glLength (p.1 j) - s₁) → x.2 ∈ Ioo (0 : ℝ) 1 →
        Ds (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j)
            (ntcZeta C j p.2) k) x +
          ∑ l, Jm (jStd.J (pt 2 : S2)) k l * Dt (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j))
            (ntNodeX C.A j) (ntNodeY C.A j) (ntcZeta C j p.2) l) x = 0 := by
  have key : ∀ k, _ := fun k => ntc_van_glDbar_iff C (jStd.J (pt 2 : S2)) hs
    (glLength (p.1 j)) (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j)
    (ntcE C + ntFiDn C j 0 p.2).1 _ hF (fun l => ntcGlRd_periodic C _ _ _ _ _ l)
    (fun l => (ntc_glueW_val C _ _ _ _ l (ntc_isRep_node C j p.2)).mono fun x hx _ => hx) k
  exact ⟨fun h k => (key k).1 (h k), fun h k => (key k).2 (h k)⟩

/-- **`p1bw4GlHolMidJ` at `j` as the Cauchy–Riemann equation of the reading `F`**: with `s₁ = 1`,
if `ζⱼ` reads `f` on the two necks of `j` (`s₀ = 1`) and `F` is smooth on the strip,
`p1bw4GlHolMidJ` holds at `j` iff `∂_s F + J₀ ∂_t F = 0` on `(1, R - 1) × (0, 1)`. -/
theorem p1bw5_glHolMidJ_iff {p : (parDom (Fin T.k → ℂ) (ntEuSc C)) 0} {j : Fin T.k}
    {f : twoSpheres.S → E2}
    (hsX : C.A.s0 (ntNodeX C.A j) = 1) (hsY : C.A.s0 (ntNodeY C.A j) = 1)
    (hX : ∀ q : ℝ × ℝ, 1 ≤ q.1 → ntcZeta C j p.2 (T.X.polar (C.A.hol (ntNodeX C.A j)) q) =
      f (Sum.inl (nodeU_chart.symm (expPolar q))))
    (hY : ∀ q : ℝ × ℝ, 1 ≤ q.1 → ntcZeta C j p.2 (T.X.polar (C.A.hol (ntNodeY C.A j)) q) =
      f (Sum.inr (nodeU_chart.symm (expPolar q))))
    (ha0 : p.1 j ≠ 0) (ha : ‖p.1 j‖ < 1 / 2) (hR : 2 < glLength (p.1 j))
    (hFs : ∀ y : ℝ × ℝ, y.1 ∈ Ioo 1 (glLength (p.1 j) - 1) → ContDiffAt ℝ ∞
      (fun y : ℝ × ℝ => nodeSec_G Neck.stdCutoff (p.1 j) f
        (nodeU_chart.symm (expPolar (y.1 + 1, y.2)))) y) :
    p1bw4GlHolMidJ C (fun _ => ntcE C) p 1 j ↔ ∀ y : ℝ × ℝ,
      y.1 ∈ Ioo 1 (glLength (p.1 j) - 1) → y.2 ∈ Ioo (0 : ℝ) 1 →
        fderiv ℝ (fun y : ℝ × ℝ => nodeSec_G Neck.stdCutoff (p.1 j) f
            (nodeU_chart.symm (expPolar (y.1 + 1, y.2)))) y (1, 0) +
          p1ncJ0 (fderiv ℝ (fun y : ℝ × ℝ => nodeSec_G Neck.stdCutoff (p.1 j) f
            (nodeU_chart.symm (expPolar (y.1 + 1, y.2)))) y (0, 1)) = 0 := by
  set F : ℝ × ℝ → E2 := fun y => nodeSec_G Neck.stdCutoff (p.1 j) f
    (nodeU_chart.symm (expPolar (y.1 + 1, y.2))) with hFdef
  have hs : (1 : ℝ) < glLength (p.1 j) - 1 := by linarith
  have hF : ∀ l, ContDiffOn ℝ ∞ (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j))
      (ntNodeX C.A j) (ntNodeY C.A j) (ntcZeta C j p.2) l)
        {x | x.1 ∈ Ioo 1 (glLength (p.1 j) - 1)} := by
    intro l y hy
    have h := ((contDiff_const (c := crd l (ntcZeta C j p.2 (C.A.node (ntNodeX C.A j))))).contDiffAt
      |> ((crdL l).contDiff.contDiffAt.comp y (hFs y hy)).sub)
    exact (h.congr_of_eventuallyEq (p1bw5_glRd_ev hsX hsY hX hY ha0 ha l hy)).contDiffWithinAt
  rw [p1bw5_glHolMidJ_iff_cr C j hs hF, ← p1ncs_J0]
  have hcr : ∀ y : ℝ × ℝ, y.1 ∈ Ioo 1 (glLength (p.1 j) - 1) → ∀ k,
      Ds (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j)) (ntNodeX C.A j)
          (ntNodeY C.A j) (ntcZeta C j p.2) k) y +
        ∑ l, Jm p1ncJ0 k l * Dt (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) (ntcZeta C j p.2) l) y =
      crd k (fderiv ℝ F y (1, 0) + p1ncJ0 (fderiv ℝ F y (0, 1))) :=
    fun y hy k => g3t_cr_crd p1ncJ0 ((hFs y hy).differentiableAt (by simp))
      (fun l => p1bw5_glRd_ev hsX hsY hX hY ha0 ha l hy) k
  constructor
  · intro h y h1 h2
    refine (g3t_eq_zero_iff_crd _).2 fun k => ?_
    rw [← hcr y h1 k]
    exact h k y h1 h2
  · intro h k y h1 h2
    rw [hcr y h1 k]
    exact (g3t_eq_zero_iff_crd _).1 (h y h1 h2) k

end Gen

/-! ## 2. On `chain3` -/

section Chain

variable (C : NTChart chain3 ntCentre3) (x : (ntEuSc C) 0)

/-- **`ζⱼ` on the main sphere**: where `χ₄ⱼ = 1`, `z ≠ -e₂` and `‖φ z‖ < 1`, it is
`φ z + Γ η_A(z)`. -/
lemma p1bw5_zeta_main (j : Fin chain3.k) {z : S2}
    (hχ : ntNChi4 chain3 j (NTSph.comp chain3.k 0 z) = 1) (hz : z ≠ -pt 2) (h1 : ‖φp z‖ < 1) :
    ntcZeta C j x (NTSph.comp chain3.k 0 z) = φp z + p1cgZetaA (ntKEta C x) z := by
  change ntcF (ntCentre3.fold (NTSph.comp chain3.k 0 z)) + ntNChi4 chain3 j
    (NTSph.comp chain3.k 0 z) • tangentCoordChange 𝓘(ℝ, E2)
      (ntCentre3.fold (NTSph.comp chain3.k 0 z)) (pt 2 : S2)
      (ntCentre3.fold (NTSph.comp chain3.k 0 z)) (ntKEta C x (NTSph.comp chain3.k 0 z)) = _
  rw [hχ, one_smul, p1ci_fold_main, ntcF, ntcCut_one (g3t_coord2 hz h1), one_smul]
  rfl

/-- **`ζⱼ` on a ghost**: where `χ₄ⱼ = 1`, it is `η`. -/
lemma p1bw5_zeta_ghost (j : Fin chain3.k) {v : Fin (chain3.k + 1)} (hv : v ≠ 0) {z : S2}
    (hχ : ntNChi4 chain3 j (NTSph.comp chain3.k v z) = 1) :
    ntcZeta C j x (NTSph.comp chain3.k v z) = ntKEta C x (NTSph.comp chain3.k v z) := by
  change ntcF (ntCentre3.fold (NTSph.comp chain3.k v z)) + ntNChi4 chain3 j
    (NTSph.comp chain3.k v z) • tangentCoordChange 𝓘(ℝ, E2)
      (ntCentre3.fold (NTSph.comp chain3.k v z)) (pt 2 : S2)
      (ntCentre3.fold (NTSph.comp chain3.k v z)) (ntKEta C x (NTSph.comp chain3.k v z)) = _
  rw [hχ, one_smul, p1ci_fold_ghost hv, ntcF_pt2, zero_add]
  exact tangentCoordChange_self (mem_extChartAt_source _)

lemma p1bw5_norm_phi_lt {q : ℝ × ℝ} (hq : 1 ≤ q.1) : ‖φp (nodeU_chart.symm (expPolar q))‖ < 1 := by
  rw [g3_norm_phi_symm, norm_expPolar]
  have : Real.exp (-2 * Real.pi * q.1) < 1 / 2 := by
    have h2 : Real.exp (-2 * Real.pi * q.1) < Real.exp (-1) :=
      Real.exp_lt_exp.2 (by nlinarith [Real.pi_gt_three])
    linarith [Real.exp_neg_one_lt_half]
  linarith

variable (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)

include hL hs0

/-- **The first neck of the main–ghost node**: `ζ₀ = φ ∘ u_A`. -/
lemma p1bw5_zetaX0 (q : ℝ × ℝ) (hq : 1 ≤ q.1) :
    ntcZeta C p1ccrMG x (chain3.X.polar (C.A.hol (ntNodeX C.A p1ccrMG)) q) =
      φp (p1cgW1 (ntExp ntCentre3 C.L (ntKEta C x)) (Sum.inl (nodeU_chart.symm (expPolar q)))) := by
  have hχ := p1bw5_chi4_neckX C p1ccrMG q (by rw [hs0]; exact hq)
  rw [p1ci_polarX0] at hχ ⊢
  have hz := nodeSa_chi_symm_ne (expPolar q)
  have h1 := p1bw5_norm_phi_lt hq
  rw [p1bw5_zeta_main C x p1ccrMG hχ hz h1, hL]
  exact ((p1cgRead_loc (ntKEta C x)).main _ hz h1).2.symm

/-- **The second neck of the main–ghost node**: `ζ₀ = η_B = φ ∘ u_B`. -/
lemma p1bw5_zetaY0 (q : ℝ × ℝ) (hq : 1 ≤ q.1) :
    ntcZeta C p1ccrMG x (chain3.X.polar (C.A.hol (ntNodeY C.A p1ccrMG)) q) =
      φp (p1cgW1 (ntExp ntCentre3 C.L (ntKEta C x)) (Sum.inr (nodeU_chart.symm (expPolar q)))) := by
  have hχ := p1bw5_chi4_neckY C p1ccrMG q (by rw [hs0]; exact hq)
  rw [p1ci_polarY0] at hχ ⊢
  rw [p1bw5_zeta_ghost C x p1ccrMG (by decide) hχ, hL]
  exact ((p1cgRead_loc (ntKEta C x)).ghost 1 (by decide) _).2.symm

/-- **The first neck of the ghost–ghost node**: `ζ₁ = η_B ∘ r = φ ∘ u_B ∘ r`. -/
lemma p1bw5_zetaX1 (q : ℝ × ℝ) (hq : 1 ≤ q.1) :
    ntcZeta C p1ccrGG x (chain3.X.polar (C.A.hol (ntNodeX C.A p1ccrGG)) q) =
      φp (p1cgW2 (ntExp ntCentre3 C.L (ntKEta C x)) (Sum.inl (nodeU_chart.symm (expPolar q)))) := by
  have hχ := p1bw5_chi4_neckX C p1ccrGG q (by rw [hs0]; exact hq)
  rw [p1ci_polarX1] at hχ ⊢
  rw [p1bw5_zeta_ghost C x p1ccrGG (by decide) hχ, hL]
  exact ((p1cgRead_loc (ntKEta C x)).ghost 1 (by decide) _).2.symm

/-- **The second neck of the ghost–ghost node**: `ζ₁ = η_C = φ ∘ u_C`. -/
lemma p1bw5_zetaY1 (q : ℝ × ℝ) (hq : 1 ≤ q.1) :
    ntcZeta C p1ccrGG x (chain3.X.polar (C.A.hol (ntNodeY C.A p1ccrGG)) q) =
      φp (p1cgW2 (ntExp ntCentre3 C.L (ntKEta C x)) (Sum.inr (nodeU_chart.symm (expPolar q)))) := by
  have hχ := p1bw5_chi4_neckY C p1ccrGG q (by rw [hs0]; exact hq)
  rw [p1ci_polarY1] at hχ ⊢
  rw [p1bw5_zeta_ghost C x p1ccrGG (by decide) hχ, hL]
  exact ((p1cgRead_loc (ntKEta C x)).ghost 2 (by decide) _).2.symm

omit x

/-- **`NTGlHolMid` at the main–ghost node**: for `p` with `0 < |a₁| < 1/2`, `R(a₁) > 2` and the
reading `F = p1bw6F β a₁ (p1cgW1 u)` of the glued map smooth on the strip, `p1bw4GlHolMidJ` at
`p1ccrMG` holds iff `∂_s F + J₀ ∂_t F = 0` on `(1, R - 1) × (0, 1)`. -/
theorem p1bw5_glHolMid0_iff {p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0}
    (ha0 : p.1 p1ccrMG ≠ 0) (ha : ‖p.1 p1ccrMG‖ < 1 / 2) (hR : 2 < glLength (p.1 p1ccrMG))
    (hFs : ∀ y : ℝ × ℝ, y.1 ∈ Ioo 1 (glLength (p.1 p1ccrMG) - 1) → ContDiffAt ℝ ∞
      (p1bw6F Neck.stdCutoff (p.1 p1ccrMG) (p1cgW1 (ntExp ntCentre3 C.L (ntKEta C p.2)))) y) :
    p1bw4GlHolMidJ C (fun _ => ntcE C) p 1 p1ccrMG ↔ ∀ y : ℝ × ℝ,
      y.1 ∈ Ioo 1 (glLength (p.1 p1ccrMG) - 1) → y.2 ∈ Ioo (0 : ℝ) 1 →
        fderiv ℝ (p1bw6F Neck.stdCutoff (p.1 p1ccrMG)
            (p1cgW1 (ntExp ntCentre3 C.L (ntKEta C p.2)))) y (1, 0) +
          p1ncJ0 (fderiv ℝ (p1bw6F Neck.stdCutoff (p.1 p1ccrMG)
            (p1cgW1 (ntExp ntCentre3 C.L (ntKEta C p.2)))) y (0, 1)) = 0 :=
  p1bw5_glHolMidJ_iff (f := fun z => φp (p1cgW1 (ntExp ntCentre3 C.L (ntKEta C p.2)) z))
    (hs0 _) (hs0 _) (p1bw5_zetaX0 C p.2 hL hs0) (p1bw5_zetaY0 C p.2 hL hs0) ha0 ha hR hFs

/-- **`NTGlHolMid` at the ghost–ghost node**: as `p1bw5_glHolMid0_iff`, at `p1ccrGG` with the
reading `p1bw6F β a₂ (p1cgW2 u)`. -/
theorem p1bw5_glHolMid1_iff {p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0}
    (ha0 : p.1 p1ccrGG ≠ 0) (ha : ‖p.1 p1ccrGG‖ < 1 / 2) (hR : 2 < glLength (p.1 p1ccrGG))
    (hFs : ∀ y : ℝ × ℝ, y.1 ∈ Ioo 1 (glLength (p.1 p1ccrGG) - 1) → ContDiffAt ℝ ∞
      (p1bw6F Neck.stdCutoff (p.1 p1ccrGG) (p1cgW2 (ntExp ntCentre3 C.L (ntKEta C p.2)))) y) :
    p1bw4GlHolMidJ C (fun _ => ntcE C) p 1 p1ccrGG ↔ ∀ y : ℝ × ℝ,
      y.1 ∈ Ioo 1 (glLength (p.1 p1ccrGG) - 1) → y.2 ∈ Ioo (0 : ℝ) 1 →
        fderiv ℝ (p1bw6F Neck.stdCutoff (p.1 p1ccrGG)
            (p1cgW2 (ntExp ntCentre3 C.L (ntKEta C p.2)))) y (1, 0) +
          p1ncJ0 (fderiv ℝ (p1bw6F Neck.stdCutoff (p.1 p1ccrGG)
            (p1cgW2 (ntExp ntCentre3 C.L (ntKEta C p.2)))) y (0, 1)) = 0 :=
  p1bw5_glHolMidJ_iff (f := fun z => φp (p1cgW2 (ntExp ntCentre3 C.L (ntKEta C p.2)) z))
    (hs0 _) (hs0 _) (p1bw5_zetaX1 C p.2 hL hs0) (p1bw5_zetaY1 C p.2 hL hs0) ha0 ha hR hFs

end Chain

/-! ## 3. The hypotheses are satisfiable -/

lemma p1bw5_w_lt {y : ℝ × ℝ} (hy : 1 < y.1) : ‖expPolar (y.1 + 1, y.2)‖ < 1 / 2 := by
  rw [norm_expPolar]
  have h2 : Real.exp (-2 * Real.pi * (y.1 + 1)) < Real.exp (-1) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_gt_three])
  linarith [Real.exp_neg_one_lt_half]

/-- The reading `F` is smooth on `s > 1` when the four readings of `u` are. -/
lemma p1bw5_contDiffAt_F {a : ℂ} {η : Section E2 chain3.X}
    (H : P1bw7Cmp ∞ (ntExp ntCentre3 p1NLoc η)) {y : ℝ × ℝ} (hy : 1 < y.1) :
    ContDiffAt ℝ ∞ (p1bw6F Neck.stdCutoff a (p1cgW1 (ntExp ntCentre3 p1NLoc η))) y ∧
      ContDiffAt ℝ ∞ (p1bw6F Neck.stdCutoff a (p1cgW2 (ntExp ntCentre3 p1NLoc η))) y := by
  set w := expPolar (y.1 + 1, y.2)
  have hw0 : w ≠ 0 := expPolar_ne_zero _
  have hcw : nodeSa_c a / w ≠ 0 := div_ne_zero (nodeSa_c_ne_zero a) hw0
  have hT : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => expPolar (y.1 + 1, y.2)) y :=
    (contDiff_expPolar.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)).contDiffAt
  have hg1 := p1bw6_contDiffAt_g isCutoff_stdCutoff a (W := p1cgW1 (ntExp ntCentre3 p1NLoc η))
    le_rfl hw0 (p1bw7_main_read_loc η H hw0 (p1bw5_w_lt hy))
    (p1bw7_ghost_read_loc η H hcw).1
  have hg2 := p1bw6_contDiffAt_g isCutoff_stdCutoff a (W := p1cgW2 (ntExp ntCentre3 p1NLoc η))
    le_rfl hw0 (p1bw7_ghost_read_loc η H hw0).2.1 (p1bw7_ghost_read_loc η H hcw).2.2
  exact ⟨ContDiffAt.comp (g := p1bw6g Neck.stdCutoff a (p1cgW1 (ntExp ntCentre3 p1NLoc η))) y hg1
    hT, ContDiffAt.comp (g := p1bw6g Neck.stdCutoff a (p1cgW2 (ntExp ntCentre3 p1NLoc η))) y hg2
    hT⟩

/-- **The hypotheses of `p1bw5_glHolMid0_iff` and `p1bw5_glHolMid1_iff` hold together**: on a
corner chart (`C.L = p1NLoc`, `s₀ = 1`), at the point `((1/5, 1/5), 0)`. -/
theorem p1bw5_sat :
    ∃ (C : NTChart chain3 ntCentre3), C.L = p1NLoc ∧ (∀ o, C.A.s0 o = 1) ∧
      ∃ p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0,
        (∀ j, p.1 j ≠ 0 ∧ ‖p.1 j‖ < 1 / 2 ∧ 2 < glLength (p.1 j)) ∧
        (∀ y : ℝ × ℝ, 1 < y.1 →
          ContDiffAt ℝ ∞ (p1bw6F Neck.stdCutoff (p.1 p1ccrMG)
            (p1cgW1 (ntExp ntCentre3 C.L (ntKEta C p.2)))) y ∧
          ContDiffAt ℝ ∞ (p1bw6F Neck.stdCutoff (p.1 p1ccrGG)
            (p1cgW2 (ntExp ntCentre3 C.L (ntKEta C p.2)))) y) := by
  obtain ⟨C, h1, hL, -⟩ := p1corner_exists_chart
  obtain ⟨r, hr, -, h2⟩ := p1bw7_exists_chain3 C
  have H0 := h2 0 (Submodule.zero_mem _) (by simpa using hr)
  rw [hL] at H0
  refine ⟨C, hL, h1, ((fun _ => ((1 / 5 : ℝ) : ℂ)), 0), fun j => ⟨?_, ?_, ?_⟩, fun y hy => ?_⟩
  · change ((1 / 5 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (by norm_num : (1 / 5 : ℝ) ≠ 0)
  · change ‖((1 / 5 : ℝ) : ℂ)‖ < 1 / 2
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  · exact ntg1_glLength_gt 2 (by norm_num)
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num)
  · rw [hL]
    exact ⟨(p1bw5_contDiffAt_F H0 hy).1, (p1bw5_contDiffAt_F H0 hy).2⟩

end GWMemoir
