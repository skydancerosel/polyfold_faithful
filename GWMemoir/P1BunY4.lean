import GWMemoir.P1BunY3

/-!
# The rows of the filled section at a node of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §4.3 (the equations (4.17)–(4.18), pp. 83–84) and (4.18) (p. 116).

Let `C` be a tree chart with `s₀ = 1`, `(a, x)` a point of the retract, and `j` a node with
`aⱼ ≠ 0` such that the readings of the glued map at the two necks of `j` are those of a pair `Wⱼ`
on two spheres.  Then the rows of the filled section `f′(a, x)` at the necks of `j` are
`F₃(β_a) D` and `-F₄(β_a) D` for `s > 2`, `D = ½ (∂_s F + J₀ ∂_t F)` (`p1by_row_X`, `p1by_row_Y`).

* **`p1by_sec_gen`**: a form `Ξ` represents `f′(a, x)` when it is the section of the nodal chart
  on the discs, on the necks up to `s = 3` and on the necks of the nodes with `aⱼ = 0`, and has
  the above representatives at the necks of the nodes with `aⱼ ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff stdCutoff glLength glTwist βa Van)

local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

section Rows

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} {C : NTChart T c} {hcap : NTNodeDiscs c}
  {p : (parDom (Fin T.k → ℂ) (ntEuSc C)) 0}

/-- The readings of the glued map at the two necks of the node `j` are those of the pair `W`. -/
structure P1byRd (C : NTChart T c) (j : Fin T.k) (x : (ntEuSc C) 0) (W : twoSpheres.S → S2) :
    Prop where
  X : ∀ q : ℝ × ℝ, 1 ≤ q.1 → ntcZeta C j x (T.X.polar (C.A.hol (ntNodeX C.A j)) q) =
    φp (W (Sum.inl (nodeU_chart.symm (expPolar q))))
  Y : ∀ q : ℝ × ℝ, 1 ≤ q.1 → ntcZeta C j x (T.X.polar (C.A.hol (ntNodeY C.A j)) q) =
    φp (W (Sum.inr (nodeU_chart.symm (expPolar q))))

/-- The shifted row of `w` at the first neck of `j`. -/
abbrev p1byP (C : NTChart T c) (j : Fin T.k) (w : (ntFib C) 0) (k : NN) :
    H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) := ntGP C.δ C.h0 C.hmono (ntNodeX C.A j) 0 k w.1

/-- The reflected row of `w` at the second neck of `j`, with the sign of `∂_s`. -/
abbrev p1byN (C : NTChart T c) (j : Fin T.k) (a : ℂ) (w : (ntFib C) 0) (k : NN) :
    H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) :=
  ntGN C.δ C.h0 C.hmono (glLength a) (glTwist a) (ntNodeY C.A j) 0 k w.1

lemma p1by_GP_Q₂ (j : Fin T.k) (w : (ntFib C) 0) (k : NN) :
    ntGP C.δ C.h0 C.hmono (ntNodeX C.A j) 0 k (ntRegQ₂ C j 0 w).1 = p1byP C j w k :=
  congrArg (Neck.shH _ 0) (p1bv_Q₂_neck C j w k).1

lemma p1by_GN_Q₂ (j : Fin T.k) (a : ℂ) (w : (ntFib C) 0) (k : NN) :
    ntGN C.δ C.h0 C.hmono (glLength a) (glTwist a) (ntNodeY C.A j) 0 k
      (ntRegQ₂ C j 0 w).1 = p1byN C j a w k :=
  congrArg (fun u => -(Neck.reflH _ _ u)) (p1bv_Q₂_neck C j w k).2

local notation "vl" => valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T
set_option quotPrecheck false in
local notation "Fl" => ntFillG C hcap (fun _ => ntcE C) p

variable (hU : NTCentreUp C) (hs0 : ∀ o, C.A.s0 o = 1) (hb : NTCapBall C (ntPtdRad C hcap))
  (hp : p ∈ ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
  (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
  {j : Fin T.k} (ha0 : p.1 j ≠ 0)

set_option quotPrecheck false in
local notation "RR" => glLength (p.1 j)

include hpa ha0 in
/-- `R(aⱼ) > 8` on the retract. -/
lemma p1by_len : 8 < glLength (p.1 j) :=
  (p1bw9_len_bounds C (p1bw9_len C ha0 ((norm_le_pi_norm p.1 j).trans_lt hpa))).2.2

include hU hpa ha0 in
/-- The hat gluing of `K₂ x + D e` vanishes on `(1, R - 1)`, its anti-gluing everywhere. -/
lemma p1by_K_rows (k : NN) :
    Van (Ioo 1 (RR - 1)) (vl (ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff RR
        (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k
        ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (ntcE C)).1)) ∧
      Van univ (vl (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff RR
        (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k
        ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (ntcE C)).1)) := by
  have hR8 := p1by_len hpa ha0
  have hDe := ntDeNear_ntcE C hU 1
  refine ntg1_hat_anti_of_near C.δ C.h0 C.hmono _ _ _ _ (by linarith) _ k ?_ ?_
  · rw [ntg1_K_neck C (fun _ => ntcE C)]; exact (hDe j k).1
  · rw [ntg1_K_neck C (fun _ => ntcE C)]; exact (hDe j k).2

include hU hb hp hpa hO ha0 in
/-- **The anti-glued equation**: `(β_a - 1) ξ⁺ + β_a τξ⁻ = 0` on the whole line. -/
lemma p1by_anti (k : NN) :
    ∀ᵐ x ∂cyl, (βa stdCutoff RR x.1 - 1) * vl (p1byP C j Fl k) x +
        βa stdCutoff RR x.1 * vl (p1byN C j (p.1 j) Fl k) x = 0 := by
  have hR8 := p1by_len hpa ha0
  have h1 := ntg1_van_sub (nt_fillG_anti_core_univ C hcap hb (fun _ => ntcE C) j hp hpa hO
    ha0 (by linarith) k) (p1by_K_rows hU hpa ha0 k).2
  rw [← map_sub, add_sub_cancel_right] at h1
  have h2 := Neck.val_mulHL_add (Neck.m5 isCutoff_stdCutoff RR (2 + 0))
    (Neck.m1 isCutoff_stdCutoff RR (2 + 0))
    (ntGP C.δ C.h0 C.hmono (ntNodeX C.A j) 0 k (ntRegQ₂ C j 0 Fl).1)
    (ntGN C.δ C.h0 C.hmono RR (glTwist (p.1 j)) (ntNodeY C.A j) 0 k
      (ntRegQ₂ C j 0 Fl).1)
  filter_upwards [h1, h2] with x e1 e2
  rw [← p1by_GP_Q₂, ← p1by_GN_Q₂]
  exact e2.symm.trans (e1 (mem_univ _))

variable {W : twoSpheres.S → S2} (hW : P1byRd C j p.2 W) (hN : P1byNk (p.1 j) W)

include hU hs0 hb hp hpa ha0 hW hN in
/-- **The glued equation**: `β_a ξ⁺ + (1 - β_a) τξ⁻ = D_k` on `(1, R - 1) × S¹`. -/
lemma p1by_hat (ha : ‖p.1 j‖ < 1 / 2) (k : NN) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (RR - 1) →
      βa stdCutoff RR x.1 * vl (p1byP C j Fl k) x +
        (1 - βa stdCutoff RR x.1) * vl (p1byN C j (p.1 j) Fl k) x =
      p1byDk (p.1 j) W k x := by
  have hR8 := p1by_len hpa ha0
  have hev : ∀ (y : ℝ × ℝ), y.1 ∈ Ioo 1 (RR - 1) → ∀ l, _ := fun y hy l =>
    p1bw5_glRd_ev (C := C) (x := p.2) (f := fun z => φp (W z)) (hs0 _) (hs0 _) hW.X hW.Y ha0 ha l hy
  have hF : ∀ l, ContDiffOn ℝ 1 (ntcGlRd C RR (glTwist (p.1 j))
      (ntNodeX C.A j) (ntNodeY C.A j) (ntcZeta C j p.2) l)
        {x | x.1 ∈ Ioo 1 (RR - 1)} := by
    intro l y hy
    have h := (((crdL l).contDiff (n := 1)).contDiffAt.comp y (hN.F hy.1)).sub (contDiff_const
        (c := crd l (ntcZeta C j p.2 (C.A.node (ntNodeX C.A j))))).contDiffAt
    exact (h.congr_of_eventuallyEq (hev y hy l)).contDiffWithinAt
  have h0 := nt_fillG_hat C hcap hb (fun _ => ntcE C) j hp ha0 k
  have h1 := (p1by_K_rows (C := C) hU hpa ha0 k).1
  have h2 := Neck.val_mulHL_add (Neck.m1 isCutoff_stdCutoff RR (2 + 0))
    (Neck.m2 isCutoff_stdCutoff RR (2 + 0))
    (ntGP C.δ C.h0 C.hmono (ntNodeX C.A j) 0 k (ntRegQ₂ C j 0 Fl).1)
    (ntGN C.δ C.h0 C.hmono RR (glTwist (p.1 j)) (ntNodeY C.A j) 0 k
      (ntRegQ₂ C j 0 Fl).1)
  have h3 := p1bv_val_glDbar C (jStd.J (pt 2 : S2)) (a := 1) (b := RR - 1) (by linarith) RR
    (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j)
    (ntcE C + ntFiDn C j 0 p.2).1 _ hF (fun l => ntcGlRd_periodic C _ _ _ _ _ l)
    (fun l => (ntc_glueW_val C _ _ _ _ l (ntc_isRep_node C j p.2)).mono fun x hx _ => hx) k
  set Hq := ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff RR
    (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k (ntRegQ₂ C j 0 Fl).1
    with hHq
  set Hk := ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff RR (glTwist (p.1 j))
    (ntNodeX C.A j) (ntNodeY C.A j) 0 k
    ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (ntcE C)).1
  set Gl := ntSmGlDbar C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2))
    (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff RR (glTwist (p.1 j))
      (ntNodeX C.A j) (ntNodeY C.A j) 0) k (ntcE C + ntFiDn C j 0 p.2).1
  have h4 : Van (Ioo 1 (RR - 1)) (vl (Hq - (1 / 2 : ℝ) • Gl)) := by
    have e : Hq - (1 / 2 : ℝ) • Gl = (Hq + Hk - (1 / 2 : ℝ) • Gl) - Hk := by abel
    rw [e, map_sub]
    exact ntg1_van_sub h0 h1
  rw [map_sub, map_smul] at h4
  filter_upwards [h2, h3, h4, Lp.coeFn_sub (vl Hq) ((1 / 2 : ℝ) • vl Gl),
    Lp.coeFn_smul (1 / 2 : ℝ) (vl Gl)] with x e2 e3 e4 e5 e6 hx
  have e7 := e4 hx
  rw [e5, Pi.sub_apply, e6, Pi.smul_apply, e3 hx, smul_eq_mul, sub_eq_zero] at e7
  rw [← p1by_GP_Q₂, ← p1by_GN_Q₂]
  refine e2.symm.trans (e7.trans ?_)
  change _ = (1 / 2 : ℝ) * crd k _
  rw [← p1ncs_J0]
  refine congrArg (fun r : ℝ => (1 / 2 : ℝ) * r) ?_
  exact g3t_cr_crd p1ncJ0 ((hN.F hx.1).differentiableAt (by simp))
    (fun l => hev x hx l) k

include hU hs0 hb hp hpa hO ha0 hW hN in
/-- **The rows of `f′` in the middle of the neck**: `ξ⁺ = F₃(β_a) D_k`, `τξ⁻ = F₄(β_a) D_k` on
`(1, R - 1) × S¹`. -/
theorem p1by_rows_mid (ha : ‖p.1 j‖ < 1 / 2) (k : NN) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (RR - 1) →
      vl (p1byP C j Fl k) x = Neck.F3 (βa stdCutoff RR x.1) * p1byDk (p.1 j) W k x ∧
        vl (p1byN C j (p.1 j) Fl k) x = Neck.F4 (βa stdCutoff RR x.1) * p1byDk (p.1 j) W k x := by
  filter_upwards [p1by_anti hU hb hp hpa hO ha0 k, p1by_hat hU hs0 hb hp hpa ha0 hW hN ha k]
    with x h1 h2 hx
  have h2 := h2 hx
  set b := βa stdCutoff RR x.1
  have hg := Neck.gam_ne b
  rw [← h2, Neck.F3, Neck.F4]
  constructor
  · field_simp
    linear_combination (b - 1) * h1
  · field_simp
    linear_combination b * h1

include hU hb hp hpa hO ha0 in
/-- **The rows of `f′` beyond the overlap**: `ξ⁺ = 0` for `s ≥ R/2 + 1`, `τξ⁻ = 0` for
`s ≤ R/2 - 1`. -/
theorem p1by_rows_far (k : NN) :
    ∀ᵐ x ∂cyl, (RR / 2 + 1 ≤ x.1 → vl (p1byP C j Fl k) x = 0) ∧
      (x.1 ≤ RR / 2 - 1 → vl (p1byN C j (p.1 j) Fl k) x = 0) := by
  filter_upwards [p1by_anti hU hb hp hpa hO ha0 k] with x h1
  constructor
  · intro hx
    rw [Neck.βa_zero isCutoff_stdCutoff hx] at h1
    linarith
  · intro hx
    rw [Neck.βa_one isCutoff_stdCutoff hx] at h1
    linarith

include hU hs0 hb hp hpa hO ha0 hW hN in
/-- **The row of `f′(a, x)` at the first neck of `j`**, `s > 2`. -/
theorem p1by_row_X (ha : ‖p.1 j‖ < 1 / 2) (k : NN) :
    ∀ᵐ q ∂cyl, 2 < q.1 → vl (((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2
        (ntNodeX C.A j, k)) q =
      Neck.F3 (βa stdCutoff RR (q.1 - 1)) * p1byDk (p.1 j) W k (q.1 - 1, q.2) := by
  have hR8 := p1by_len hpa ha0
  set f := ((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 (ntNodeX C.A j, k)
  have hq := (Neck.measurePreserving_shT 1 0).quasiMeasurePreserving
  have e : f = Neck.shH 1 0 (p1byP C j Fl k) := by
    have h := Neck.shH_shH' (hδ := Neck.δ_nonneg C.δ C.h0 C.hmono 0) (m := 2 + 0) 1 0 f
    rw [neg_zero] at h
    rw [← h]
    change _ = Neck.shH 1 0 (Neck.shH (-C.A.s0 (ntNodeX C.A j)) 0 f)
    rw [hs0]
  filter_upwards [Neck.val_shH 1 0 (p1byP C j Fl k), Neck.ae_snd_mem,
    hq.ae (p1by_rows_mid hU hs0 hb hp hpa hO ha0 hW hN ha k),
    hq.ae (p1by_rows_far hU hb hp hpa hO ha0 k)] with q h1 h2 h3 h4 hq2
  have e1 : Neck.shT 1 0 q = (q.1 - 1, q.2) :=
    Prod.ext rfl (Neck.rot_of_mem h2)
  rw [e, h1, e1]
  rw [e1] at h3 h4
  by_cases hq3 : q.1 - 1 < RR - 1
  · exact (h3 ⟨by simp only; linarith, hq3⟩).1
  · have h5 := h4.1 (by simp only; linarith)
    rw [h5, Neck.βa_zero isCutoff_stdCutoff (by linarith)]
    simp [Neck.F3]

include hU hs0 hb hp hpa hO ha0 hW hN in
/-- **The row of `f′(a, x)` at the second neck of `j`**, `2 < s < R`, and `0` for
`s ≥ R/2 + 2`. -/
theorem p1by_row_Y (ha : ‖p.1 j‖ < 1 / 2) (k : NN) :
    ∀ᵐ q ∂cyl, (2 < q.1 → q.1 < RR →
      vl (((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 (ntNodeY C.A j, k)) q =
      -(Neck.F4 (βa stdCutoff RR (RR + 1 - q.1)) *
        p1byDk (p.1 j) W k (RR + 1 - q.1, glTwist (p.1 j) - q.2))) ∧
      (RR / 2 + 2 ≤ q.1 →
        vl (((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 (ntNodeY C.A j, k)) q = 0) := by
  have hR8 := p1by_len hpa ha0
  set ϑ := glTwist (p.1 j)
  set f := ((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 (ntNodeY C.A j, k)
  have hq := (Neck.measurePreserving_rfT (RR + 1) ϑ).quasiMeasurePreserving
  have e : f = -(Neck.reflH (RR + 1) ϑ (p1byN C j (p.1 j) Fl k)) := by
    change f = -(Neck.reflH (RR + 1) ϑ (-(Neck.reflH (RR + C.A.s0 (ntNodeY C.A j)) ϑ f)))
    rw [hs0, map_neg, neg_neg]
    exact (Neck.reflH_reflH _ _ _).symm
  have e' : vl f = -(vl (Neck.reflH (RR + 1) ϑ (p1byN C j (p.1 j) Fl k))) := by
    rw [e, map_neg]
  rw [e']
  filter_upwards [Neck.val_reflH (RR + 1) ϑ (p1byN C j (p.1 j) Fl k),
    hq.ae (p1by_rows_mid hU hs0 hb hp hpa hO ha0 hW hN ha k),
    hq.ae (p1by_rows_far hU hb hp hpa hO ha0 k),
    Lp.coeFn_neg (vl (Neck.reflH (RR + 1) ϑ (p1byN C j (p.1 j) Fl k)))] with q h1 h3 h4 h5
  obtain ⟨m, hm⟩ := Neck.rot_int' ϑ q.2
  have e1 : Neck.rfT (RR + 1) ϑ q = (RR + 1 - q.1, ϑ - q.2 + m) := Prod.ext rfl hm
  rw [h5, Pi.neg_apply, h1, e1]
  rw [e1] at h3 h4
  constructor
  · intro hq1 hq2
    have h6 := (h3 ⟨by simp only; linarith, by simp only; linarith⟩).2
    rw [h6, p1by_Dk_per hN (by linarith)]
  · intro hq1
    rw [h4.2 (by simp only; linarith), neg_zero]

end Rows

/-! ## The representation of the filled section -/

section Rep

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} {C : NTChart T c} {hcap : NTNodeDiscs c}
  {p : (parDom (Fin T.k → ℂ) (ntEuSc C)) 0}

local notation "vl" => valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
set_option quotPrecheck false in
local notation "Fl" => ntFillG C hcap (fun _ => ntcE C) p

variable (hU : NTCentreUp C) (hs0 : ∀ o, C.A.s0 o = 1) (hb : NTCapBall C (ntPtdRad C hcap))
  (hp : p ∈ ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
  (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)

include hs0 hp hpa in
/-- **`f′(a, x) - ntN x` is carried by the far part `s > 3` of the necks.** -/
lemma p1by_fillG_sub_far : ntIsFar 3 (((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) -
    ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0)) := by
  have hσ : ∀ j, p.1 j ≠ 0 → ∀ j', (3 : ℝ) + 2 < glLength (p.1 j) / 2 + C.A.s0 j' :=
    fun j hj j' => by rw [hs0]; linarith [p1by_len hpa hj]
  have hj : ∀ j, ‖p.1 j‖ < (ntFiMod C j).r := fun j =>
    ((norm_le_pi_norm p.1 j).trans_lt hp.1).trans_le (ntA0_le C j)
  have e : ((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) -
      ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) =
      ((ntGl C (fun _ => ntcE C) p).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) +
        -((ntEAnti C (fun _ => ntcE C) p.1).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) := by
    change (((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) +
      ((ntGl C (fun _ => ntcE C) p).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) -
      ((ntEAnti C (fun _ => ntcE C) p.1).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0)) - _ = _
    abel
  rw [e]
  refine ntbg_isFar_add ?_ (ntbg_isFar_neg ?_)
  · unfold ntGl
    rw [ntbg_val_sum]
    exact ntbg_isFar_sum _ fun j _ => ntGlJ_isFar C _ j (hj j) (hσ j)
  · unfold ntEAnti
    rw [ntbg_val_sum]
    exact ntbg_isFar_sum _ fun j _ => ntEAntiJ_isFar C _ j (hj j) (hσ j)

/-- Representatives at a neck agree where the forms do. -/
lemma p1by_neckRep_congr {o : Fin C.A.nn} {ξ ξ' : Form E2 T.X} {q : ℝ × ℝ}
    (h : C.A.s0 o ≤ q.1 → ξ (T.X.polar (C.A.hol o) q) = ξ' (T.X.polar (C.A.hol o) q)) (k : NN) :
    formNeckRep C.ntAtlas o k ξ q = formNeckRep C.ntAtlas o k ξ' q := by
  change Real.smoothTransition (q.1 - C.A.s0 o) * crd k (tangentCoordChange 𝓘(ℝ, E2)
      (c.fold (T.X.polar (C.A.hol o) q)) (c.fold (C.A.node o))
      (c.fold (T.X.polar (C.A.hol o) q)) (ξ (T.X.polar (C.A.hol o) q) _)) =
    Real.smoothTransition (q.1 - C.A.s0 o) * crd k (tangentCoordChange 𝓘(ℝ, E2)
      (c.fold (T.X.polar (C.A.hol o) q)) (c.fold (C.A.node o))
      (c.fold (T.X.polar (C.A.hol o) q)) (ξ' (T.X.polar (C.A.hol o) q) _))
  by_cases hq : C.A.s0 o ≤ q.1
  · rw [h hq]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]

include hU hs0 hb hp hpa hO in
/-- **A form with the readings of the filled section represents it.** -/
theorem p1by_sec_gen (H : NTZeroHypO C hcap p.2) (hh : ∀ j, ‖p.1 j‖ < 1 / 2)
    (W : Fin T.k → twoSpheres.S → S2) (hW : ∀ j, p.1 j ≠ 0 → P1byRd C j p.2 (W j))
    (hN : ∀ j, p.1 j ≠ 0 → P1byNk (p.1 j) (W j)) (Ξ : Form E2 T.X)
    (hdisc : ∀ i, ∀ q ∈ closedDisc, Ξ (T.X.discPt (C.A.center i) (C.A.ε i) q) =
      ntSecF c C.L (ntKEta C p.2) (T.X.discPt (C.A.center i) (C.A.ε i) q))
    (hneck : ∀ j o, (o = ntNodeX C.A j ∨ o = ntNodeY C.A j) → ∀ q : ℝ × ℝ, 1 ≤ q.1 →
      (q.1 ≤ 3 ∨ p.1 j = 0) → Ξ (T.X.polar (C.A.hol o) q) =
        ntSecF c C.L (ntKEta C p.2) (T.X.polar (C.A.hol o) q))
    (hX : ∀ j, p.1 j ≠ 0 → ∀ (k : NN) (q : ℝ × ℝ), 2 < q.1 →
      formNeckRep C.ntAtlas (ntNodeX C.A j) k Ξ q =
        Neck.F3 (βa stdCutoff (glLength (p.1 j)) (q.1 - 1)) *
          p1byDk (p.1 j) (W j) k (q.1 - 1, q.2))
    (hY : ∀ j, p.1 j ≠ 0 → ∀ (k : NN) (q : ℝ × ℝ), 2 < q.1 → q.1 < glLength (p.1 j) →
      formNeckRep C.ntAtlas (ntNodeY C.A j) k Ξ q =
        -(Neck.F4 (βa stdCutoff (glLength (p.1 j)) (glLength (p.1 j) + 1 - q.1)) *
          p1byDk (p.1 j) (W j) k (glLength (p.1 j) + 1 - q.1, glTwist (p.1 j) - q.2)))
    (hY0 : ∀ j, p.1 j ≠ 0 → ∀ (k : NN) (q : ℝ × ℝ), glLength (p.1 j) / 2 + 2 ≤ q.1 →
      formNeckRep C.ntAtlas (ntNodeY C.A j) k Ξ q = 0) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) Ξ (Fl).1 := by
  have hfar := p1by_fillG_sub_far (hcap := hcap) hs0 hp hpa
  have hr := H.rep
  set f : (fibreBlocks C.A C.δ C.h0 C.hmono) 0 := (Fl).1 with hf
  set n : (fibreBlocks C.A C.δ C.h0 C.hmono) 0 :=
    ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) with hn
  set ξ₀ : Form E2 T.X := ntSecF c C.L (ntKEta C p.2)
  refine ⟨fun i d k => ?_, fun (o : Fin C.A.nn) k => ?_⟩
  · -- the discs
    have e1 : f.1 (i, d, k) = n.1 (i, d, k) := by
      have h : f.1 - n.1 = 0 := hfar.1
      rw [sub_eq_zero] at h
      rw [h]
    have e2 : formDiscRep C.ntAtlas i d k Ξ = formDiscRep C.ntAtlas i d k ξ₀ := funext fun q => by
      by_cases hq : q ∈ closedDisc
      · change discCut q * crd k (formAt c.fold (C.A.center i) Ξ
            (T.X.discPt (C.A.center i) (C.A.ε i) q) (EuclideanSpace.single d 1)) =
          discCut q * crd k (formAt c.fold (C.A.center i) ξ₀
            (T.X.discPt (C.A.center i) (C.A.ε i) q) (EuclideanSpace.single d 1))
        unfold formAt
        rw [hdisc i q hq]
      · have h0 : discCut q = 0 := Real.smoothTransition.zero_of_nonpos (by
          simp only [closedDisc, mem_ofPred_eq, not_le] at hq; linarith)
        change discCut q * _ = discCut q * _
        rw [h0, zero_mul, zero_mul]
    rw [e2]
    change (vl (f.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [e1]
    exact hr.1 i d k
  · -- the necks
    obtain ⟨j, hj⟩ := ntg1_neck_node C o
    change (vl (f.2 (o, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    by_cases ha0 : p.1 j = 0
    · have ho : ntNeckOf C j o := by
        rcases hj with rfl | rfl
        exacts [ntPtd_neckOf_X C j, ntPtd_neckOf_Y C j]
      have e : f.2 (o, k) = n.2 (o, k) := p1bw4_fillG_neck_of_zero C hcap _ ha0 (o, k) ho
      rw [e]
      refine (hr.2 o k).trans (Eventually.of_forall fun q => ?_)
      exact p1by_neckRep_congr (fun hq => (hneck j o hj q (by rwa [hs0] at hq)
        (Or.inr ha0)).symm) k
    have hnear : ∀ᵐ q ∂cyl, q.1 ≤ 3 → vl (f.2 (o, k)) q = formNeckRep C.ntAtlas o k Ξ q := by
      have h1 : Van (Iic 3) (vl (f.2 (o, k)) - vl (n.2 (o, k))) := by
        exact (congrArg (Van (Iic 3)) (map_sub vl (f.2 (o, k)) (n.2 (o, k)))).mp (hfar.2 (o, k))
      filter_upwards [h1, Lp.coeFn_sub (vl (f.2 (o, k))) (vl (n.2 (o, k))), hr.2 o k]
        with q e1 e2 e3 hq
      have e4 := e1 hq
      rw [e2, Pi.sub_apply, sub_eq_zero] at e4
      refine e4.trans (e3.trans ?_)
      exact p1by_neckRep_congr (fun hq' => (hneck j o hj q (by rwa [hs0] at hq')
        (Or.inl hq)).symm) k
    have hR8 := p1by_len hpa ha0
    rcases hj with rfl | rfl
    · filter_upwards [hnear, p1by_row_X hU hs0 hb hp hpa hO ha0 (hW j ha0) (hN j ha0) (hh j) k]
        with q h1 h2
      by_cases hq : q.1 ≤ 3
      · exact h1 hq
      · exact (h2 (by linarith)).trans (hX j ha0 k q (by linarith)).symm
    · filter_upwards [hnear, p1by_row_Y hU hs0 hb hp hpa hO ha0 (hW j ha0) (hN j ha0) (hh j) k]
        with q h1 h2
      by_cases hq : q.1 ≤ 3
      · exact h1 hq
      · by_cases hq3 : q.1 < glLength (p.1 j)
        · exact (h2.1 (by linarith) hq3).trans (hY j ha0 k q (by linarith) hq3).symm
        · exact (h2.2 (by linarith)).trans (hY0 j ha0 k q (by linarith)).symm

end Rep

end GWMemoir
