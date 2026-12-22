import GWMemoir.P1BunZ10
import GWMemoir.P1BunT27

/-!
# The projection `ρ_a` of the one-node charts on pointwise forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and §4.3 (the equations (4.17)–(4.18), pp. 83–84), for the tree charts on `S² ∪ S²`.

Let `C` be a tree chart on two spheres with `s₀ = 1`, `0 < |a| < 1/2`, `R(a)/2 ≥ σ + 3`, and `T`
the transports `p1bu1TrN` along a glued map.  If the blocks `w` represent the form `F` along
`u₀`, then

* **`p1bz11_theta_rep`**: `(1 - π̂_a)` on the blocks (`ntThL`) represents `(1 - π̂_a) ν`
  (`zyTheta`), for `ν` along the constant map `e₂`;
* `p1bz11_theta_Q`, `p1bz11_U_theta`: the cut-offs of the second sphere in `Q₂ⱼ` and `Uⱼ` do not
  enter, since `(1 - π̂_a) ν` is carried by the glued region;
* **`p1bz11_tau_rep`**: `U Θ_a (Q F)` is represented by `τ_a w` (`p1b3Tau`);
* **`p1bz11_BH_rep`**: `B (H F)` is represented by `ρ_a w` (`p1b3Rho`); so on the fibre
  `ρ_a w = w` the forms `F` and `B (H F)` have the same representative.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff hatG1 hatG2 hatG3 hatG4 shH reflH mulHL shT rfT rot)

local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "st" => Real.smoothTransition

/-! ## 1. The region where `(1 - π̂_a) ν` vanishes -/

section Far

variable {a : ℂ}

/-- Off `±e₂` a point is `σ(s, t)` with `s = -log|χ|/2π`. -/
lemma p1bz11_exists_PS {z : S2} (hz : z ≠ -pt 2) (h0 : nodeU_chart z ≠ 0) :
    ∃ p : ℝ × ℝ, zyPS p = z ∧ p.1 = -Real.log ‖nodeU_chart z‖ / (2 * Real.pi) := by
  obtain ⟨p, hp, hp1⟩ := exists_expPolar_eq h0
  exact ⟨p, by rw [zyPS, hp]; exact nodeU_chart.left_inv ((nodeSa_mem_chi_source_iff z).2 hz), hp1⟩

/-- **For `|χ(z)| ≥ e^{-πR}` or `z = -e₂`: `b_a(z) = 1` and `b_a(I_a z) = 0`.** -/
lemma p1bz11_far (ha : a ∈ t4kΛ) {z : S2}
    (h : z = -pt 2 ∨ z ≠ -pt 2 ∧ Real.exp (-Real.pi * glLength a) ≤ ‖nodeU_chart z‖) :
    zyB a z = 1 ∧ zyB a (t4kI a z) = 0 := by
  rcases h with rfl | ⟨hz, h⟩
  · exact ⟨t4kG_neg _, by rw [zyI_neg ha]; exact t4kG_pt2 _⟩
  have hpos : 0 < ‖nodeU_chart z‖ := (Real.exp_pos _).trans_le h
  obtain ⟨p, rfl, hp⟩ := p1bz11_exists_PS hz (norm_pos_iff.1 hpos)
  have hl : -Real.pi * glLength a ≤ Real.log ‖nodeU_chart (zyPS p)‖ := (Real.le_log_iff_exp_le hpos).2 h
  have hs : p.1 ≤ glLength a / 2 := by
    rw [hp, div_le_iff₀ (by positivity)]
    linarith
  constructor
  · have e : p = (p.1 - 1 + 1, p.2) := Prod.ext (by simp) rfl
    rw [e, zyB_PS]
    exact βa_one isCutoff_stdCutoff (by linarith)
  · have e : ((glLength a + 2 - p.1, glTwist a - p.2) : ℝ × ℝ) =
        (glLength a + 1 - p.1 + 1, glTwist a - p.2) := Prod.ext (by ring) rfl
    rw [zyI_PS ha, e, zyB_PS]
    exact βa_zero isCutoff_stdCutoff (by linarith)

/-- The points of height `≤ 43/50` are in this region. -/
lemma p1bz11_far_ht (ha : a ∈ t4kΛ) {z : S2} (hz : p1nsHt z ≤ 43 / 50) :
    zyB a z = 1 ∧ zyB a (t4kI a z) = 0 := by
  refine p1bz11_far ha ?_
  by_cases h2 : z = -pt 2
  · exact Or.inl h2
  refine Or.inr ⟨h2, ?_⟩
  have hR := Neck.four_lt_glLength ha.1 ha.2
  have he : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-2 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have := p1bu1_chi_ge h2 hz
  linarith [p1ns_exp_lt]

/-- `(1 - π̂_a) ν = 0` on the first sphere where `b_a = 1`. -/
lemma p1bz11_theta_inl_zero (ν : Form E2 twoSpheres) {z : S2} (h : zyB a z = 1) :
    zyTheta a ν (Sum.inl z) = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  change zyTh1 a ν z v = 0
  rw [zyTh1_apply, h, zy_hatG2_one, zero_smul, add_zero]
  simp [hatG1, F4]

/-- `(1 - π̂_a) ν = 0` on the second sphere where `b_a ∘ I_a = 0`. -/
lemma p1bz11_theta_inr_zero (ν : Form E2 twoSpheres) {w : S2} (h : zyB a (t4kI a w) = 0) :
    zyTheta a ν (Sum.inr w) = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  change zyTh2 a ν (t4kI a w) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v) = 0
  erw [zyTh2_apply]
  rw [h, zy_hatG3_zero, zero_smul, zero_add]
  simp [hatG4]

/-- `(1 - π̂_a) ν` depends only on `ν₁` and on `ν₂` where `b_a ∘ I_a ≠ 0`. -/
lemma p1bz11_theta_congr (ha : a ∈ t4kΛ) {ν ν' : Form E2 twoSpheres}
    (h1 : ∀ z : S2, ν (Sum.inl z) = ν' (Sum.inl z))
    (h2 : ∀ w : S2, zyB a (t4kI a w) ≠ 0 → ν (Sum.inr w) = ν' (Sum.inr w)) :
    zyTheta a ν = zyTheta a ν' := by
  have hQ : ∀ z : S2, zyB a z ≠ 0 → zyQ a ν z = zyQ a ν' z := fun z hz => by
    have h := h2 (t4kI a z) (by rw [t4kI_invol ha]; exact hz)
    exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z)) h
  have e1 : zyTh1 a ν = zyTh1 a ν' := funext fun z : S2 => by
    change hatG1 (zyB a z) • ν (Sum.inl z) + hatG2 (zyB a z) • zyQ a ν z =
      hatG1 (zyB a z) • ν' (Sum.inl z) + hatG2 (zyB a z) • zyQ a ν' z
    rw [h1 z]
    by_cases hz : zyB a z = 0
    · rw [hz]; simp [hatG2]
    · rw [hQ z hz]
  have e2 : zyTh2 a ν = zyTh2 a ν' := funext fun z : S2 => by
    change hatG3 (zyB a z) • ν (Sum.inl z) + hatG4 (zyB a z) • zyQ a ν z =
      hatG3 (zyB a z) • ν' (Sum.inl z) + hatG4 (zyB a z) • zyQ a ν' z
    rw [h1 z]
    by_cases hz : zyB a z = 0
    · rw [hz]; simp [hatG4]
    · rw [hQ z hz]
  rw [zyTheta, zyTheta, e1, e2]

end Far

/-! ## 2. The blocks of `(1 - π̂_a) ν` -/

section Rep

variable (C : NTChart sphTree2 ntCentre2)

/-- The representatives at the neck of the first sphere, along the constant map. -/
lemma p1bz11_neckRep_inl {o : Fin C.A.nn} (ho : C.A.node o = Sum.inl (pt 2))
    (ξ : Form E2 twoSpheres) (k : NN) (q : ℝ × ℝ) :
    formNeckRep (X := sphTree2.X) C.A o k ξ q =
      st (q.1 - C.A.s0 o) * zyR Sum.inl k ξ q := by
  have hh : C.A.hol o = nodeChart (Sum.inl (pt 2)) := by
    rw [C.hA o, sphTree2_nodeChart _ (g3t_node_nodal C o), ho]; rfl
  change st (q.1 - C.A.s0 o) * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
    (pt 2 : S2) (ξ (twoSpheres.polar (C.A.hol o) q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (C.A.hol o)) q (1, 0)))) = _
  rw [hh, zy_polar_inl, zy_mfderiv_polar_inl]
  exact congrArg (fun r => st (q.1 - C.A.s0 o) * crd k r)
    (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2)) (z := (pt 2 : S2))
      (mem_extChartAt_source _))

/-- The representatives at the neck of the second sphere, along the constant map. -/
lemma p1bz11_neckRep_inr {o : Fin C.A.nn} (ho : C.A.node o = Sum.inr (pt 2))
    (ξ : Form E2 twoSpheres) (k : NN) (q : ℝ × ℝ) :
    formNeckRep (X := sphTree2.X) C.A o k ξ q =
      st (q.1 - C.A.s0 o) * zyR Sum.inr k ξ q := by
  have hh : C.A.hol o = nodeChart (Sum.inr (pt 2)) := by
    rw [C.hA o, sphTree2_nodeChart _ (g3t_node_nodal C o), ho]
  change st (q.1 - C.A.s0 o) * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
    (pt 2 : S2) (ξ (twoSpheres.polar (C.A.hol o) q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (C.A.hol o)) q (1, 0)))) = _
  rw [hh, zy_polar_inr, zy_mfderiv_polar_inr]
  exact congrArg (fun r => st (q.1 - C.A.s0 o) * crd k r)
    (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2)) (z := (pt 2 : S2))
      (mem_extChartAt_source _))

variable {a : ℂ}

/-- **`(1 - π̂_a) ν` vanishes on the closed discs of the tree chart.** -/
lemma p1bz11_theta_disc (ha : a ∈ t4kΛ) (hR : ntSpSig C + 3 ≤ glLength a / 2)
    (ν : Form E2 twoSpheres) (i : Fin C.A.nd) {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    zyTheta a ν (sphTree2.X.discPt (C.A.center i) (C.A.ε i) p) = 0 := by
  have hfar := p1bz_far_lt_sig C
  have key : ∀ z : S2, (sphTree2.X.discPt (C.A.center i) (C.A.ε i) p = Sum.inl z ∨
      sphTree2.X.discPt (C.A.center i) (C.A.ε i) p = Sum.inr z) →
      zyB a z = 1 ∧ zyB a (t4kI a z) = 0 := fun z hz => by
    refine p1bz11_far ha ?_
    by_cases h2 : z = -pt 2
    · exact Or.inl h2
    refine Or.inr ⟨h2, le_trans (Real.exp_le_exp.2 ?_) (p1bz_disc_chi C i hp z hz h2)⟩
    nlinarith [Real.pi_pos]
  rcases hd : (sphTree2.X.discPt (C.A.center i) (C.A.ε i) p : S2 ⊕ S2) with z | w
  · exact p1bz11_theta_inl_zero ν (key z (Or.inl hd)).1
  · exact p1bz11_theta_inr_zero ν (key w (Or.inr hd)).2

local notation "TH" => ntThL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
  (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ) 0

/-- **The blocks `(1 - π̂_a) v` represent `(1 - π̂_a) ν`** when `v` represents `ν` along the
constant map, on a tree chart with `s₀ = 1`, for `R/2 ≥ σ + 3`. -/
theorem p1bz11_theta_rep (ha : a ∈ t4kΛ) (h1 : ∀ o, C.A.s0 o = 1)
    (hR : ntSpSig C + 3 ≤ glLength a / 2) {ν : Form E2 twoSpheres}
    {v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0} (hr : IsFormRep (X := sphTree2.X) ν v) :
    IsFormRep (X := sphTree2.X) (zyTheta a ν) (TH v) := by
  have hR4 : 4 ≤ glLength a / 2 := by linarith [ntSpSig_one C]
  have hst : ∀ x : ℝ, 1 ≤ x → st x = 1 := fun x hx => Real.smoothTransition.one_of_one_le hx
  have hnX : C.A.node (ntNodeX C.A p1nbJ) = Sum.inl (pt 2) := g3t_nodeX C
  have hnY : C.A.node (ntNodeY C.A p1nbJ) = Sum.inr (pt 2) := g3t_nodeY C
  have hxy := ntNodeX_ne_ntNodeY C.A p1nbJ
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · filter_upwards [val_zero_ae (k := 2) (hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0)] with p hp
    rw [show fDiscBlock (TH v) i d k = 0 from rfl, hp]
    simp only [formDiscRep, Pi.zero_apply]
    by_cases hc : discCut p = 0
    · rw [hc, zero_mul]
    · have hθ := p1bz11_theta_disc C ha hR ν i (tsupport_discCut (subset_tsupport _ hc))
      have : formAt (fun _ => (pt 2 : S2)) (C.A.center i) (zyTheta a ν : Form E2 sphTree2.X)
          (sphTree2.X.discPt (C.A.center i) (C.A.ε i) p) = 0 := by
        unfold formAt; rw [hθ]; simp
      rw [this]; simp
  set R := glLength a with hRdef
  set ϑ := glTwist a with hϑdef
  set jx := ntNodeX C.A p1nbJ
  set jy := ntNodeY C.A p1nbJ
  set fX : ℝ × ℝ → ℝ := fun p => st (p.1 - 1) * zyR Sum.inl k ν p with hfX
  set fY : ℝ × ℝ → ℝ := fun p => st (p.1 - 1) * zyR Sum.inr k ν p with hfY
  have hpX : ∀ s t (n : ℤ), fX (s, t + n) = fX (s, t) := fun s t n => by
    simp only [hfX]; rw [zyR_add_int]
  have hpY : ∀ s t (n : ℤ), fY (s, t + n) = fY (s, t) := fun s t n => by
    simp only [hfY]; rw [zyR_add_int]
  have hFx : (valCLM 2 (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (v.2 (jx, k)) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fX := (hr.2 jx k).trans (EventuallyEq.of_eq (funext fun p => by
        rw [p1bz11_neckRep_inl C hnX, h1]))
  have hFy : (valCLM 2 (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (v.2 (jy, k)) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fY := (hr.2 jy k).trans (EventuallyEq.of_eq (funext fun p => by
        rw [p1bz11_neckRep_inr C hnY, h1]))
  have hP : (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntGP C.δ C.h0 C.hmono jx 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun y => fX (y.1 + 1, y.2) := by
    have e := zy_val_shH hFx hpX (-C.A.s0 jx) 0
    refine e.trans (Eventually.of_forall fun y => ?_)
    simp only [h1, sub_neg_eq_add, sub_zero]
  have hN : (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntGN C.δ C.h0 C.hmono R ϑ jy 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun y => -fY (R + 1 - y.1, ϑ - y.2) := by
    have e := zy_val_neg (zy_val_reflH hFy hpY (R + C.A.s0 jy) ϑ)
    refine e.trans (Eventually.of_forall fun y => ?_)
    simp only [h1]
  have hj : j = jx ∨ j = jy := by
    obtain ⟨j', ho⟩ := ntg1_neck_node C j
    rwa [p1nb_fin_eq j'] at ho
  rcases hj with rfl | rfl
  · -- the first neck
    have hTP : (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
        (ntTP C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 k v) : ℝ × ℝ → ℝ)
          =ᵐ[cyl] fun y => hatG1 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
            hatG2 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2) := by
      filter_upwards [Neck.val_mulHL_add (multβ isCutoff_stdCutoff R Neck.contDiff_hatG1 (2 + 0))
        (multβ isCutoff_stdCutoff R Neck.contDiff_hatG2 (2 + 0)) (ntGP C.δ C.h0 C.hmono jx 0 k v)
        (ntGN C.δ C.h0 C.hmono R ϑ jy 0 k v), hP, hN] with y e1 e2 e3
      exact e1.trans (by rw [e2, e3])
    have hper : ∀ s t (n : ℤ), (fun y : ℝ × ℝ => hatG1 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
        hatG2 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2)) (s, t + n) =
        (fun y : ℝ × ℝ => hatG1 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
        hatG2 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2)) (s, t) := fun s t n => by
      have e : ϑ - (t + n) = (ϑ - t) + ((-n : ℤ) : ℝ) := by push_cast; ring
      simp only [e, hpX, hpY]
    have hX := zy_val_shH hTP hper 1 0
    have hb : (TH v).2 (jx, k) = shH (C.A.s0 jx) 0
        (ntTP C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 k v) := by
      change ntThBlk C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 (jx, k) v = _
      rw [ntThBlk, if_pos rfl]; rfl
    change (valCLM 2 (Neck.δ_nonneg C.δ C.h0 C.hmono 0) ((TH v).2 (jx, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [hb, h1]
    filter_upwards [hX] with p hp
    rw [p1bz11_neckRep_inl C hnX, h1, hp]
    obtain ⟨s, t⟩ := p
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by ring⟩
    simp only [hfX, hfY, zyR, add_sub_cancel_right, sub_zero]
    rw [zyTheta_read_inl ha, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have e1 : R + 1 - u - 1 = R - u := by ring
    rw [e1]
    by_cases hh : hatG2 (βa stdCutoff R u) = 0
    · rw [hh]; ring
    · obtain ⟨hb0, hb1⟩ := zy_hatG2_ne hh
      obtain ⟨hl, hu⟩ := zy_βa_mid hb0 hb1
      rw [hst u (by linarith), hst (R - u) (by linarith)]
      ring
  · -- the second neck
    have hTN : (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
        (ntTN C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 k v) : ℝ × ℝ → ℝ)
          =ᵐ[cyl] fun y => hatG3 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
            hatG4 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2) := by
      filter_upwards [Neck.val_mulHL_add (multβ isCutoff_stdCutoff R Neck.contDiff_hatG3 (2 + 0))
        (multβ isCutoff_stdCutoff R Neck.contDiff_hatG4 (2 + 0)) (ntGP C.δ C.h0 C.hmono jx 0 k v)
        (ntGN C.δ C.h0 C.hmono R ϑ jy 0 k v), hP, hN] with y e1 e2 e3
      exact e1.trans (by rw [e2, e3])
    have hper : ∀ s t (n : ℤ), (fun y : ℝ × ℝ => hatG3 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
        hatG4 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2)) (s, t + n) =
        (fun y : ℝ × ℝ => hatG3 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
        hatG4 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2)) (s, t) := fun s t n => by
      have e : ϑ - (t + n) = (ϑ - t) + ((-n : ℤ) : ℝ) := by push_cast; ring
      simp only [e, hpX, hpY]
    have hY := zy_val_neg (zy_val_reflH hTN hper (R + 1) ϑ)
    have hb : (TH v).2 (jy, k) = -reflH (R + C.A.s0 jy) ϑ
        (ntTN C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 k v) := by
      change ntThBlk C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 (jy, k) v = _
      rw [ntThBlk, if_neg (Ne.symm hxy), if_pos rfl]; rfl
    change (valCLM 2 (Neck.δ_nonneg C.δ C.h0 C.hmono 0) ((TH v).2 (jy, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [hb, h1]
    filter_upwards [hY] with p hp
    rw [p1bz11_neckRep_inr C hnY, h1, hp]
    obtain ⟨s, t⟩ := p
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by ring⟩
    simp only [hfX, hfY, zyR, add_sub_cancel_right]
    rw [zyTheta_read_inr ha, map_add, map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← hRdef, ← hϑdef]
    have e1 : R + 1 - (u + 1) = R - u := by ring
    have e2 : R + 1 - (R - u) = u + 1 := by ring
    have e3 : ϑ - (ϑ - t) = t := by ring
    have e4 : R - u + 1 = R + 1 - u := by ring
    rw [e1, e2, e3, e4, add_sub_cancel_right]
    by_cases hh : hatG3 (βa stdCutoff R (R - u)) = 0
    · rw [hh]; ring
    · obtain ⟨hb0, hb1⟩ := zy_hatG3_ne hh
      obtain ⟨hl, hu⟩ := zy_βa_mid hb0 hb1
      rw [hst u (by linarith), hst (R - u) (by linarith)]
      ring

end Rep

/-! ## 3. `U Θ_a Q` and `τ_a` -/

section Tau

/-- The cut-off of the node of `sphTree2` on either sphere is the cut-off of the height. -/
lemma p1bz11_cut {lo hi : ℝ} (z : S2) :
    ntNodeCut sphTree2 lo hi p1nbJ (Sum.inl z) = p1nsCut lo hi z ∧
      ntNodeCut sphTree2 lo hi p1nbJ (Sum.inr z) = p1nsCut lo hi z := by
  have e : ntCutS lo hi true z = p1nsCut lo hi z := by
    rw [ntCutS, p1nsCut, p1nsHt_eq, ntHt_true]
  have h0 : ntCut sphTree2 lo hi (sphTree2.ends p1nbJ).1 (Sum.inl z) = ntCutS lo hi true z :=
    if_pos rfl
  have h1 : ntCut sphTree2 lo hi (sphTree2.ends p1nbJ).2 (Sum.inl z) = 0 :=
    if_neg (show ¬ ((0 : Fin 2) = 1) by decide)
  have h2 : ntCut sphTree2 lo hi (sphTree2.ends p1nbJ).1 (Sum.inr z) = 0 :=
    if_neg (show ¬ ((1 : Fin 2) = 0) by decide)
  have h3 : ntCut sphTree2 lo hi (sphTree2.ends p1nbJ).2 (Sum.inr z) = ntCutS lo hi true z :=
    if_pos rfl
  constructor
  · exact (congrArg₂ (· + ·) h0 h1).trans ((add_zero _).trans e)
  · exact (congrArg₂ (· + ·) h2 h3).trans ((zero_add _).trans e)

variable {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres) (hU : ∀ z : S2, IsUnit (p1bu1M η z))

/-- `(1 - π̂_a)` of the reading `Q F` is that of `Q₂ F = χ₄ Γ⁻¹ F`. -/
lemma p1bz11_theta_Q (F : Form E2 twoSpheres) :
    zyTheta a ((p1bu1TrN ha η hU).Q F) =
      zyTheta a (ntDownF ntCentre2 (ntNChi4 sphTree2 p1nbJ) F : Form E2 twoSpheres) := by
  refine p1bz11_theta_congr ha (fun z => ?_) fun w hw => ?_
  · change p1bu1Chi z • (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z).comp (F (Sum.inl z)) =
      ntNChi4 sphTree2 p1nbJ (Sum.inl z) • (tangentCoordChange 𝓘(ℝ, E2)
        (ntCentre2.fold (Sum.inl z)) (pt 2 : S2) (ntCentre2.fold (Sum.inl z))).comp (F (Sum.inl z))
    rw [ntNChi4, (p1bz11_cut z).1, ntCentre2_fold]
    rfl
  · change F (Sum.inr w) = ntNChi4 sphTree2 p1nbJ (Sum.inr w) • (tangentCoordChange 𝓘(ℝ, E2)
        (ntCentre2.fold (Sum.inr w)) (pt 2 : S2) (ntCentre2.fold (Sum.inr w))).comp (F (Sum.inr w))
    have hh : 43 / 50 < p1nsHt w := by
      by_contra hc
      exact hw (p1bz11_far_ht ha (not_lt.1 hc)).2
    rw [ntNChi4, (p1bz11_cut w).2, p1nsCut_eq_one (by norm_num) hh.le, one_smul, ntCentre2_fold]
    exact ContinuousLinearMap.ext fun v =>
      (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2)) (z := (pt 2 : S2))
        (mem_extChartAt_source _)).symm

/-- `U` on `(1 - π̂_a) ν` is `χ₃ Γ`. -/
lemma p1bz11_U_theta (ν : Form E2 twoSpheres) :
    (p1bu1TrN ha η hU).U (zyTheta a ν) =
      (ntUpF ntCentre2 (ntNChi3 sphTree2 p1nbJ) (zyTheta a ν) : Form E2 twoSpheres) := by
  funext x
  rcases x with z | w
  · change p1bu1Chi3 z • (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z).comp
        (zyTheta a ν (Sum.inl z)) = ntNChi3 sphTree2 p1nbJ (Sum.inl z) •
          (ntGam ntCentre2 (Sum.inl z)).comp (zyTheta a ν (Sum.inl z))
    rw [ntNChi3, (p1bz11_cut z).1]
    have e : ntGam ntCentre2 (Sum.inl z) = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z := by
      change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (ntCentre2.fold (Sum.inl z))
        (ntCentre2.fold (Sum.inl z)) = _
      rw [ntCentre2_fold]
      rfl
    rw [e]
  · change zyTheta a ν (Sum.inr w) = ntNChi3 sphTree2 p1nbJ (Sum.inr w) •
          (ntGam ntCentre2 (Sum.inr w)).comp (zyTheta a ν (Sum.inr w))
    by_cases hh : p1nsHt w ≤ 43 / 50
    · rw [p1bz11_theta_inr_zero ν (p1bz11_far_ht ha hh).2]
      simp
    · rw [ntNChi3, (p1bz11_cut w).2, p1nsCut_eq_one (by norm_num) (by linarith), one_smul]
      refine ContinuousLinearMap.ext fun v => (ntGam_of_eq ntCentre2 ?_ _).symm
      rw [ntCentre2_fold]; rfl

variable (C : NTChart sphTree2 ntCentre2)

/-- **`τ_a w` represents `U Θ_a (Q F)`** when `w` represents `F`. -/
theorem p1bz11_tau_rep (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C) {F : Form E2 twoSpheres}
    {w : (ntFib C) 0} (hr : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (F : Form E2 sphTree2.X) w.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      ((p1bu1TrN ha η hU).U (zyTheta a ((p1bu1TrN ha η hU).Q F)) : Form E2 sphTree2.X)
      (p1b3Tau C (fun _ => a) w).1 := by
  have hsm : ntSmSmall (sphTree2.ntSmNodeAt jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ p1nbJ)
      a := ⟨ha.1, hs.trans_le (p1gb9_ntSpA1_le_r C p1nbJ)⟩
  have hsum : p1b3Tau C (fun _ => a) w = ntFiUp C p1nbJ (ntFiMod C p1nbJ).hdF 0
      (ntIdxTh C p1nbJ a (ntRegQ₂ C p1nbJ 0 w)) := by
    rw [p1b3Tau_apply]
    exact Fintype.sum_eq_single p1nbJ fun j hj => absurd (p1nb_fin_eq j) hj
  have h4 : IsFormRep (A := C.A) (ntDownF ntCentre2 (ntNChi4 sphTree2 p1nbJ) F)
      (ntRegQ₂ C p1nbJ 0 w).1 := by
    rw [ntRegQ₂_coe, ntQ₂B, ntDnFB_zero]
    exact ntDownF_isFormRep C (ntNChi4_for C p1nbJ) hr
  have h5 := p1bz11_theta_rep C ha h1 (ntSpA1_len C ha.1 hs) h4
  rw [← ntIdxTh_val C p1nbJ hsm] at h5
  have h6 := ntUpF_isFormRep C (ntNChi3_for C p1nbJ) h5
  have e : (p1bu1TrN ha η hU).U (zyTheta a ((p1bu1TrN ha η hU).Q F)) =
      (ntUpF ntCentre2 (ntNChi3 sphTree2 p1nbJ) (zyTheta a
        (ntDownF ntCentre2 (ntNChi4 sphTree2 p1nbJ) F : Form E2 twoSpheres)) :
          Form E2 twoSpheres) := by
    rw [p1bz11_theta_Q]
    exact p1bz11_U_theta ha η hU _
  rw [hsum, ntFiUp_coe, ntUB, ntUpFB_zero, e]
  exact h6

/-- **`ρ_a w` represents `B (H F)`** when `w` represents `F`. -/
theorem p1bz11_BH_rep (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C) {F : Form E2 twoSpheres}
    {w : (ntFib C) 0} (hr : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (F : Form E2 sphTree2.X) w.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      ((p1bu1TrN ha η hU).B ((p1bu1TrN ha η hU).H F) : Form E2 sphTree2.X)
      (p1b3Rho C (fun _ => a) 0 w).1 := by
  have e : ((p1bu1TrN ha η hU).B ((p1bu1TrN ha η hU).H F) : Form E2 sphTree2.X) =
      (F : Form E2 sphTree2.X) -
        ((p1bu1TrN ha η hU).U (zyTheta a ((p1bu1TrN ha η hU).Q F)) : Form E2 sphTree2.X) :=
    P1Bu1Tr.BH _ ha F
  have h : (p1b3Rho C (fun _ => a) 0 w).1 = w.1 - (p1b3Tau C (fun _ => a) w).1 :=
    congrArg Subtype.val (p1b3Rho_apply C (fun _ => a) w)
  rw [e, h]
  exact hr.sub (p1bz11_tau_rep ha η hU C h1 hs hr)

end Tau

end GWMemoir
