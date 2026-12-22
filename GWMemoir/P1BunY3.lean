import GWMemoir.P1BunY2

/-!
# The hat gluing of forms along a glued pair of maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorems 2.49 and 2.50,
pp. 49–52), (4.18) (p. 116) and Theorem 1.12 (p. 9), for the target `ℙ¹`.

Let `W = (f, g)` be a pair of maps `S² → S²` with `f(z)` in the chart at `e₂` for `z` of height
`≥ 1/2` and `g` with values in this chart, and `G = ⊕_a W` the glued map.  Forms on the first
sphere have values in frames `M(z)` of the tangent spaces along `f`; forms on the second sphere
have values in the frame at `e₂`.

* **`p1byTr`**: the transports and cut-offs (`P1Bu1Tr`) along `G`; `p1byTr_J`: `H` commutes with
  the complex structures; `p1by_B_sub`: `B` is additive;
* `p1byS a W = B (∂̄G)`.  Off the glued region it is `(M⁻¹ ∂̄f, ∂̄g)` (**`p1byS_inl_far`**,
  **`p1byS_inr_far`**), and at the two necks it is `F₃(β_a) D` and `-F₄(β_a) D`,
  `D = ½ (∂_s F + J₀ ∂_t F)`, `F` the reading of `G` in the neck (**`p1byS_inl_neck`**,
  **`p1byS_inr_neck`**).

With `f = u_A`, `f = u_B ∘ r` and `f = ⊕_{a₁}(u_A, u_B) ∘ M_{c₁}` these are the gluings of the
corner charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff stdCutoff glLength glTwist βa)

local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The transports -/

section Tr

/-- `B` is additive. -/
lemma p1by_B_sub {a : ℂ} (T : P1Bu1Tr E2 a) (g h : Form E2 sphere3) :
    T.B (g - h) = T.B g - T.B h := by
  funext x
  rcases x with z | w
  · change T.B (g - h) (Sum.inl z) = T.B g (Sum.inl z) - T.B h (Sum.inl z)
    by_cases hc : T.χ z = 1
    · rw [T.B_inl_of_eq hc, T.B_inl_of_eq hc, T.B_inl_of_eq hc]
      refine ContinuousLinearMap.ext fun v => ?_
      change T.Γi z (Neck.F3 (zyB a z) • T.Ki z (g z v - h z v)) =
        T.Γi z (Neck.F3 (zyB a z) • T.Ki z (g z v)) - T.Γi z (Neck.F3 (zyB a z) • T.Ki z (h z v))
      rw [map_sub, smul_sub, map_sub]
    · rw [T.B_inl_of_ne hc, T.B_inl_of_ne hc, T.B_inl_of_ne hc]
      exact ContinuousLinearMap.ext fun v => map_sub (T.Mi z) (g z v) (h z v)
  · change T.B (g - h) (Sum.inr w) = T.B g (Sum.inr w) - T.B h (Sum.inr w)
    rw [T.B_inr, T.B_inr, T.B_inr, p1bu1Cut_inr, p1bu1Cut_inr, p1bu1Cut_inr]
    refine ContinuousLinearMap.ext fun v => ?_
    change Neck.F4 (zyB a (t4kI a w)) • T.Ki (t4kI a w) (g (t4kI a w) _ - h (t4kI a w) _) =
      Neck.F4 (zyB a (t4kI a w)) • T.Ki (t4kI a w) (g (t4kI a w) _) -
        Neck.F4 (zyB a (t4kI a w)) • T.Ki (t4kI a w) (h (t4kI a w) _)
    rw [map_sub, smul_sub]

/-- `B g` at a point of the first sphere depends only on `g` there. -/
lemma p1by_B_inl_zero {a : ℂ} (T : P1Bu1Tr E2 a) {g : Form E2 sphere3} {z : S2} (h : g z = 0) :
    T.B g (Sum.inl z) = 0 := by
  by_cases hc : T.χ z = 1
  · rw [T.B_inl_of_eq hc, h]; simp
  · rw [T.B_inl_of_ne hc, h]; simp

/-- `B g` vanishes at the points of the first sphere where `b_a = 0`. -/
lemma p1by_B_inl_b {a : ℂ} (T : P1Bu1Tr E2 a) (g : Form E2 sphere3) {z : S2} (h : zyB a z = 0) :
    T.B g (Sum.inl z) = 0 := by
  have hc : T.χ z = 1 := T.hχ z (by rw [h]; exact zero_ne_one)
  rw [T.B_inl_of_eq hc, h, show Neck.F3 0 = 0 by simp [Neck.F3], zero_smul,
    ContinuousLinearMap.comp_zero]

/-- `B g` on the second sphere. -/
lemma p1by_B_inr {a : ℂ} (T : P1Bu1Tr E2 a) (g : Form E2 sphere3) (w : S2) (v : E2) :
    T.B g (Sum.inr w) v = Neck.F4 (zyB a (t4kI a w)) • T.Ki (t4kI a w)
      (g (t4kI a w) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v)) := by
  rw [T.B_inr, p1bu1Cut_inr]; rfl

variable {a : ℂ} (ha : a ∈ t4kΛ) (W : twoSpheres.S → S2) (M Mi : S2 → E2 →L[ℝ] E2)

/-- **The hypotheses on the pair `W` and the frames `M`.** -/
structure P1byFr (W : twoSpheres.S → S2) (M Mi : S2 → E2 →L[ℝ] E2) : Prop where
  l : ∀ z : S2, (M z).comp (Mi z) = ContinuousLinearMap.id ℝ E2
  r : ∀ z : S2, (Mi z).comp (M z) = ContinuousLinearMap.id ℝ E2
  src : ∀ z : S2, 1 / 2 ≤ p1nsHt z → W (Sum.inl z) ∈ (φp).source

variable {W M Mi} (hF : P1byFr W M Mi)

include hF in
/-- At height `≥ 1/2` the glued map takes values in the chart at `e₂`. -/
lemma p1by_G_src {z : S2} (hz : 1 / 2 ≤ p1nsHt z) : p1NGl stdCutoff a W z ∈ (φp).source := by
  unfold p1NGl
  split_ifs
  · exact hF.src z hz
  · exact s2_symm_mem_source _ _

/-- **The transports and cut-offs along `⊕_a W`.** -/
def p1byTr : P1Bu1Tr E2 a where
  χ := p1bu1Chi
  χ₃ := p1bu1Chi3
  Γ z := (tangentCoordChange 𝓘(ℝ, E2) (W (Sum.inl z)) (pt 2 : S2) (W (Sum.inl z))).comp (M z)
  Γi z := (Mi z).comp (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (W (Sum.inl z)) (W (Sum.inl z)))
  M := M
  Mi := Mi
  K z := tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1NGl stdCutoff a W z) (p1NGl stdCutoff a W z)
  Ki z := tangentCoordChange 𝓘(ℝ, E2) (p1NGl stdCutoff a W z) (pt 2 : S2) (p1NGl stdCutoff a W z)
  hχ z h := by
    by_contra hc
    exact h (p1bu1_b_far ha (p1bu1Chi_ht' hc).le)
  hχ₃ _ h := p1bu1Chi3_eq h
  hΓ z h := ContinuousLinearMap.ext fun w => by
    have e := congrArg (fun L : E2 →L[ℝ] E2 =>
      L (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (W (Sum.inl z)) (W (Sum.inl z)) w)) (hF.l z)
    exact (congrArg (tangentCoordChange 𝓘(ℝ, E2) (W (Sum.inl z)) (pt 2 : S2) (W (Sum.inl z)))
      e).trans (s2_tcc_inv' _ _ (hF.src z (by linarith [p1bu1Chi_ht h])) w)
  hΓ' z h := ContinuousLinearMap.ext fun w =>
    (congrArg (Mi z) (s2_tcc_inv _ _ (hF.src z (by linarith [p1bu1Chi_ht h])) (M z w))).trans
      (congrArg (fun L : E2 →L[ℝ] E2 => L w) (hF.r z))
  hM z _ := hF.l z
  hM' z _ := hF.r z
  hK z h := ContinuousLinearMap.ext fun w =>
    s2_tcc_inv _ _ (p1by_G_src hF (by linarith [p1bu1Chi_ht h])) w
  hK' z h := ContinuousLinearMap.ext fun w =>
    s2_tcc_inv' _ _ (p1by_G_src hF (by linarith [p1bu1Chi_ht h])) w
  hMK z h0 h1 := by
    have hG : p1NGl stdCutoff a W z = W (Sum.inl z) :=
      p1bu1_gl_far isCutoff_stdCutoff ha _ (p1bu1Chi_ht' h1).le
    rw [hG]
    exact ContinuousLinearMap.ext fun w =>
      (s2_tcc_inv _ _ (hF.src z (by linarith [p1bu1Chi_ht h0])) (M z w)).symm

/-- **`H` commutes with the complex structures**: `j₁` in the frames `M`, `J₀` on the second
sphere and `jStd` along `⊕_a W`. -/
theorem p1byTr_J (j₁ : S2 → E2 →L[ℝ] E2)
    (hM : ∀ z, (M z).comp (j₁ z) = (jStd.J (W (Sum.inl z))).comp (M z)) (F : Form E2 twoSpheres) :
    (p1byTr ha hF).H (P1Bu1Tr.jN j₁ p1ncJ0 F) =
      p1bu1Mz (fun z => jStd.J (p1NGl stdCutoff a W z)) ((p1byTr ha hF).H F) := by
  refine P1Bu1Tr.H_J _ _ _ _ (fun z h => ?_) (fun z h => ?_) (fun z h => ?_) F
  · refine ContinuousLinearMap.ext fun v => ?_
    have e := congrArg (fun L : E2 →L[ℝ] E2 => tangentCoordChange 𝓘(ℝ, E2) (W (Sum.inl z))
      (pt 2 : S2) (W (Sum.inl z)) (L v)) (hM z)
    exact e.trans (p1nc_tcc_j (hF.src z (by linarith [p1bu1Chi_ht h])) (M z v))
  · have hG : p1NGl stdCutoff a W z = W (Sum.inl z) :=
      p1bu1_gl_far isCutoff_stdCutoff ha _ (p1bu1Chi_ht' h).le
    change (M z).comp (j₁ z) = (jStd.J (p1NGl stdCutoff a W z)).comp (M z)
    rw [hG]
    exact hM z
  · exact p1bu1_tcc_J (p1by_G_src hF (by linarith [p1bu1Chi_ht h]))

/-- The section `B (∂̄ ⊕_a W)`. -/
def p1byS : Form E2 twoSpheres := (p1byTr ha hF).B (sphere3.dbar jStd (p1NGl stdCutoff a W))

/-- **On the first sphere off the glued region**, `B (∂̄ ⊕_a W) = M⁻¹ ∂̄f`. -/
theorem p1byS_inl_far {z : S2} (h : z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp z‖) :
    p1byS ha hF (Sum.inl z) = (Mi z).comp (sphere3.dbar jStd (fun z => W (Sum.inl z)) z) := by
  have hev : p1NGl stdCutoff a W =ᶠ[𝓝 z] fun z => W (Sum.inl z) :=
    g3_gl_far_ev isCutoff_stdCutoff a _ h
  by_cases hc : p1bu1Chi z = 1
  · have hs := hF.src z (by linarith [p1bu1Chi_ht (y := z) (by rw [hc]; exact one_ne_zero)])
    rw [p1byS, (p1byTr ha hF).B_inl_of_eq hc, p1bv_b_far h, P1Bu1Tr.F3_one, one_smul,
      g3_dbar_congr hev]
    refine ContinuousLinearMap.ext fun v => congrArg (Mi z) ?_
    change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (W (Sum.inl z)) (W (Sum.inl z))
      (tangentCoordChange 𝓘(ℝ, E2) (p1NGl stdCutoff a W z) (pt 2 : S2) (p1NGl stdCutoff a W z)
        _) = _
    rw [hev.self_of_nhds]
    exact s2_tcc_inv _ _ hs _
  · rw [p1byS, (p1byTr ha hF).B_inl_of_ne hc, g3_dbar_congr hev]; rfl

/-- **On the second sphere off the glued region**, `B (∂̄ ⊕_a W) = ∂̄g` read at `e₂`, where `g`
avoids `-e₂` and is differentiable at `w`. -/
theorem p1byS_inr_far {w : S2} (h : w = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp w‖)
    (hg : ∀ y : S2, W (Sum.inr y) ≠ -pt 2)
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : S2 => W (Sum.inr y)) w) :
    p1byS ha hF (Sum.inr w) = (tangentCoordChange 𝓘(ℝ, E2) (W (Sum.inr w)) (pt 2 : S2)
      (W (Sum.inr w))).comp (sphere3.dbar jStd (fun y => W (Sum.inr y)) w) := by
  obtain ⟨hy2, hyn⟩ := p1bv_I_far ha (p1bv_ne_pt2 h) h
  have hb : zyB a (t4kI a w) = 0 := by
    rw [p1ng_norm_phi hy2] at hyn
    rw [zyB, t4kG_of hy2]
    exact nodeSec_b_eq_zero isCutoff_stdCutoff (by linarith)
  have hev := p1bw6_gl_ghost_ev isCutoff_stdCutoff a (W := W) hy2 hyn (Eventually.of_forall
    fun _ => hg _)
  have hm := p1bv_Inv_I ha w
  have hGy : p1NGl stdCutoff a W (t4kI a w) = W (Sum.inr w) :=
    hev.self_of_nhds.trans (congrArg (fun y => W (Sum.inr y)) hm)
  -- `∂̄G` on the ghost region
  have hd' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (W ∘ Sum.inr)
      (g3Inv (nodeSa_c_ne_zero a) (t4kI a w)) := by rw [hm]; exact hd
  have e1 := (g3_dbar_congr hev).trans (nb_dbar_comp_holo (g3Inv (nodeSa_c_ne_zero a))
    (g3Inv_holo _) (u := W ∘ Sum.inr) rfl hd')
  -- `dm ∘ dI = 1`
  have hdd : ∀ v : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g3Inv (nodeSa_c_ne_zero a)) (t4kI a w)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v) = v := fun v => by
    have h1 := mfderiv_comp w ((g3Inv (nodeSa_c_ne_zero a)).contMDiff.mdifferentiableAt
      (x := t4kI a w) (by simp)) ((t4kI a).contMDiff.mdifferentiableAt (x := w) (by simp))
    have e : (g3Inv (nodeSa_c_ne_zero a) : S2 → S2) ∘ t4kI a = id := funext (p1bv_Inv_I ha)
    rw [e, mfderiv_id] at h1
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) h1).symm
  refine ContinuousLinearMap.ext fun v => ?_
  refine (p1by_B_inr _ _ w v).trans ?_
  rw [hb, show Neck.F4 0 = 1 by simp [Neck.F4], one_smul]
  change tangentCoordChange 𝓘(ℝ, E2) (p1NGl stdCutoff a W (t4kI a w)) (pt 2 : S2)
    (p1NGl stdCutoff a W (t4kI a w)) _ = _
  rw [hGy]
  refine congrArg (tangentCoordChange 𝓘(ℝ, E2) (W (Sum.inr w)) (pt 2 : S2) (W (Sum.inr w))) ?_
  refine (congrArg (fun L : E2 →L[ℝ] E2 =>
    L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v)) e1).trans ?_
  change sphere3.dbar jStd (W ∘ Sum.inr) (g3Inv (nodeSa_c_ne_zero a) (t4kI a w))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g3Inv (nodeSa_c_ne_zero a)) (t4kI a w)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v)) = _
  rw [hdd, hm]
  rfl

end Tr

/-! ## 2. The reading of `∂̄ ⊕_a W` in the neck -/

section Neck

/-- `½ e_k*(∂_s F + J₀ ∂_t F)`, `F` the reading of `⊕_a W` in the neck. -/
def p1byDk (a : ℂ) (W : twoSpheres.S → S2) (k : NN) (x : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * crd k (fderiv ℝ (p1bw6F stdCutoff a W) x (1, 0) +
    p1ncJ0 (fderiv ℝ (p1bw6F stdCutoff a W) x (0, 1)))

/-- **The regularity of a pair at the neck**: `f` avoids `-e₂` near the points of the neck of the
first sphere, and the reading `φ ∘ ⊕_a W ∘ χ⁻¹` is `C¹` there. -/
structure P1byNk (a : ℂ) (W : twoSpheres.S → S2) : Prop where
  ne : ∀ x : ℝ × ℝ, 1 < x.1 →
    ∀ᶠ y in 𝓝 (zyPS (x.1 + 1, x.2)), W (Sum.inl y) ≠ -pt 2
  c1 : ∀ x : ℝ × ℝ, 1 < x.1 → ContDiffAt ℝ 1 (p1bw6g stdCutoff a W) (expPolar (x.1 + 1, x.2))

variable {a : ℂ} {W : twoSpheres.S → S2} (hN : P1byNk a W)

include hN in
lemma P1byNk.F {x : ℝ × ℝ} (hx : 1 < x.1) : ContDiffAt ℝ 1 (p1bw6F stdCutoff a W) x := by
  have hT : ContDiff ℝ 1 (fun y : ℝ × ℝ => expPolar (y.1 + 1, y.2)) := by
    have hc : ContDiff ℝ ∞ expPolar := by simpa using contDiff_expPolar_sh 0 0
    exact (hc.of_le (by simp)).comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  exact (hN.c1 x hx).comp x hT.contDiffAt

include hN in
/-- **`∂̄ ⊕_a W` along `∂_s` at `σ(s + 1, t)`**, read at `e₂`, is `½ (∂_s F + J₀ ∂_t F)`. -/
theorem p1by_D_read {x : ℝ × ℝ} (hx : 1 < x.1) (k : NN) :
    crd k (tangentCoordChange 𝓘(ℝ, E2) (p1NGl stdCutoff a W (zyPS (x.1 + 1, x.2))) (pt 2 : S2)
      (p1NGl stdCutoff a W (zyPS (x.1 + 1, x.2)))
        (sphere3.dbar jStd (p1NGl stdCutoff a W) (zyPS (x.1 + 1, x.2))
          (zyDS (x.1 + 1, x.2)))) = p1byDk a W k x := by
  set q : ℝ × ℝ := (x.1 + 1, x.2) with hq
  set H : S2 → E2 := p1bw6H stdCutoff a W with hH
  have hy2 : zyPS q ≠ -pt 2 := zyPS_ne_neg q
  have hHd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) H (zyPS q) :=
    p1bw6_mdiff_H a hy2 (by rw [zyPS_chi]; exact (hN.c1 x hx).differentiableAt (by simp))
  have hev : p1NGl stdCutoff a W =ᶠ[𝓝 (zyPS q)] (φp).symm ∘ H :=
    p1bw6_gl_mid_ev a hy2 (hN.ne x hx)
  have hT : HasFDerivAt (fun y : ℝ × ℝ => ((y.1 + 1, y.2) : ℝ × ℝ))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := by
    have hA : HasFDerivAt (fun y : ℝ × ℝ => y + (1, 0)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
      (hasFDerivAt_id x).add_const _
    refine hA.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact Prod.ext rfl (add_zero _).symm
  have hd : ∀ v : ℝ × ℝ, fderiv ℝ (p1bw6F stdCutoff a W) x v =
      dForm (X := sphere3) H (zyPS q)
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS q : ℝ × ℝ →L[ℝ] E2) v) := fun v => by
    have h2 := mfderiv_comp q hHd (zy_mdiff_PS q)
    have h3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (H ∘ zyPS) q := hHd.comp q (zy_mdiff_PS q)
    have h4 : HasFDerivAt (H ∘ zyPS) (fderiv ℝ (H ∘ zyPS) q) q :=
      (mdifferentiableAt_iff_differentiableAt.1 h3).hasFDerivAt
    have h5 := HasFDerivAt.comp x (f := fun y : ℝ × ℝ => ((y.1 + 1, y.2) : ℝ × ℝ))
      (g := H ∘ zyPS) h4 hT
    change fderiv ℝ ((H ∘ zyPS) ∘ fun y : ℝ × ℝ => ((y.1 + 1, y.2) : ℝ × ℝ)) x v = _
    rw [h5.fderiv, ContinuousLinearMap.comp_id]
    rw [mfderiv_eq_fderiv] at h2
    exact congrArg (fun T : ℝ × ℝ →L[ℝ] E2 => T v) h2
  have hj := p1bv_DS_j q
  have h := nt_dbar_chart (X := sphere3) hev hHd (zyDS q)
  rw [show tangentCoordChange 𝓘(ℝ, E2) (p1NGl stdCutoff a W (zyPS q)) (pt 2 : S2)
      (p1NGl stdCutoff a W (zyPS q)) (sphere3.dbar jStd (p1NGl stdCutoff a W) (zyPS q) (zyDS q)) =
      _ from h, map_smul, smul_eq_mul]
  change _ = (1 / 2 : ℝ) * crd k _
  rw [hd, hd]
  refine congrArg (fun r => (1 / 2 : ℝ) * crd k r) ?_
  exact congrArg (fun r => dForm (X := sphere3) H (zyPS q) (zyDS q) +
    p1ncJ0 (dForm (X := sphere3) H (zyPS q) r)) hj.symm

include hN in
/-- `D_k` is `1`-periodic in `t`. -/
lemma p1by_Dk_per {s : ℝ} (hs : 1 < s) (t : ℝ) (m : ℤ) (k : NN) :
    p1byDk a W k (s, t + m) = p1byDk a W k (s, t) := by
  have hc : ∀ x : ℝ × ℝ, 1 < x.1 → HasFDerivAt (p1bw6F stdCutoff a W)
      (fderiv ℝ (p1bw6F stdCutoff a W) x) x := fun x hx =>
    ((hN.F hx).differentiableAt (by simp)).hasFDerivAt
  have hp : ∀ x : ℝ × ℝ, p1bw6F stdCutoff a W (x + (0, (m : ℝ))) = p1bw6F stdCutoff a W x :=
    fun x => by
      have e : expPolar (x.1 + 0 + 1, x.2 + m) = expPolar (x.1 + 1, x.2) := by
        rw [add_zero]
        exact expPolar_add_int _ _ _
      change p1bw6g stdCutoff a W (expPolar (x.1 + 0 + 1, x.2 + m)) = _
      rw [e]
  have h1 : HasFDerivAt (p1bw6F stdCutoff a W) (fderiv ℝ (p1bw6F stdCutoff a W) (s, t + m))
      (s, t) := by
    have hA : HasFDerivAt (fun y : ℝ × ℝ => y + (0, (m : ℝ)))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, t) := (hasFDerivAt_id _).add_const _
    have e0 : ((s, t) : ℝ × ℝ) + (0, (m : ℝ)) = (s, t + m) := Prod.ext (add_zero _) rfl
    have h2 := HasFDerivAt.comp (s, t) (f := fun y : ℝ × ℝ => y + (0, (m : ℝ)))
      (g := p1bw6F stdCutoff a W) (by rw [e0]; exact hc _ hs) hA
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y => (hp y).symm)
  change (1 / 2 : ℝ) * crd k _ = (1 / 2 : ℝ) * crd k _
  rw [h1.fderiv]

variable (ha : a ∈ t4kΛ) {M Mi : S2 → E2 →L[ℝ] E2} (hF : P1byFr W M Mi)

include hN in
/-- **`B (∂̄ ⊕_a W)` at the first neck**, for `s > 2`, read at `e₂` through `f`:
`F₃(β_a(s - 1)) D_k(s - 1, t)`. -/
theorem p1byS_inl_neck (k : NN) {q : ℝ × ℝ} (hq : 2 < q.1) :
    crd k ((p1byTr ha hF).Γ (zyPS q) (p1byS ha hF (Sum.inl (zyPS q)) (zyDS q))) =
      Neck.F3 (βa stdCutoff (glLength a) (q.1 - 1)) * p1byDk a W k (q.1 - 1, q.2) := by
  have hc := p1bv_chi_PS (q := q) (by linarith)
  have hne : (p1byTr ha hF).χ (zyPS q) ≠ 0 := by
    change p1bu1Chi (zyPS q) ≠ 0
    rw [hc]; exact one_ne_zero
  have hq' : ((q.1 - 1 + 1, q.2) : ℝ × ℝ) = q := Prod.ext (sub_add_cancel _ _) rfl
  have hb : zyB a (zyPS q) = βa stdCutoff (glLength a) (q.1 - 1) := by
    rw [← zyB_PS a (q.1 - 1) q.2, hq']
  have hD := p1by_D_read hN (x := (q.1 - 1, q.2)) (by simp; linarith) k
  simp only [hq'] at hD
  rw [← hD, p1byS, (p1byTr ha hF).B_inl_of_eq hc, hb]
  have e := congrArg (fun L : E2 →L[ℝ] E2 => L
    (Neck.F3 (βa stdCutoff (glLength a) (q.1 - 1)) • (p1byTr ha hF).Ki (zyPS q)
      (sphere3.dbar jStd (p1NGl stdCutoff a W) (zyPS q) (zyDS q))))
    ((p1byTr ha hF).hΓ (zyPS q) hne)
  refine (congrArg (crd k) e).trans ?_
  change crd k (Neck.F3 _ • (p1byTr ha hF).Ki (zyPS q) _) = _
  rw [map_smul, smul_eq_mul]
  rfl

include hN in
/-- **`B (∂̄ ⊕_a W)` at the second neck**, for `s < R`:
`-F₄(β_a(R + 1 - s)) D_k(R + 1 - s, ϑ - t)`. -/
theorem p1byS_inr_neck (k : NN) {q : ℝ × ℝ} (hq2 : q.1 < glLength a) :
    crd k (p1byS ha hF (Sum.inr (zyPS q)) (zyDS q)) =
      -(Neck.F4 (βa stdCutoff (glLength a) (glLength a + 1 - q.1)) *
        p1byDk a W k (glLength a + 1 - q.1, glTwist a - q.2)) := by
  set r : ℝ × ℝ := (glLength a + 2 - q.1, glTwist a - q.2) with hr
  have hq' : ((glLength a + 1 - q.1 + 1, glTwist a - q.2) : ℝ × ℝ) = r :=
    Prod.ext (by simp only [hr]; ring) rfl
  have hb : zyB a (zyPS r) = βa stdCutoff (glLength a) (glLength a + 1 - q.1) := by
    rw [← zyB_PS a (glLength a + 1 - q.1) (glTwist a - q.2), hq']
  have hD := p1by_D_read hN (x := (glLength a + 1 - q.1, glTwist a - q.2)) (by simp; linarith) k
  simp only [hq'] at hD
  have e1 := zyDI_PS ha q
  have e2 := zyI_PS ha q
  rw [← hD]
  refine (congrArg (crd k) (p1by_B_inr (p1byTr ha hF) _ (zyPS q) (zyDS q))).trans ?_
  rw [e1, e2, hb, map_smul, smul_eq_mul, ← mul_neg, ← map_neg]
  refine congrArg (fun r => Neck.F4 (βa stdCutoff (glLength a) (glLength a + 1 - q.1)) * crd k r) ?_
  have e3 : sphere3.dbar jStd (p1NGl stdCutoff a W) (zyPS r) (-zyDS r) =
      -(sphere3.dbar jStd (p1NGl stdCutoff a W) (zyPS r) (zyDS r)) := map_neg _ _
  exact (congrArg ((p1byTr ha hF).Ki (zyPS r)) e3).trans (map_neg _ _)

/-- `B (∂̄ ⊕_a W)` vanishes at the second neck where `β_a(R + 1 - s) = 1`. -/
theorem p1byS_inr_zero {q : ℝ × ℝ} (hq : glLength a / 2 + 2 ≤ q.1) :
    p1byS ha hF (Sum.inr (zyPS q)) = 0 := by
  have hq' : ((glLength a + 1 - q.1 + 1, glTwist a - q.2) : ℝ × ℝ) =
    (glLength a + 2 - q.1, glTwist a - q.2) := Prod.ext (by ring) rfl
  have hb : zyB a (t4kI a (zyPS q)) = 1 := by
    rw [zyI_PS ha q, ← hq', zyB_PS]
    exact Neck.βa_one isCutoff_stdCutoff (by linarith)
  refine ContinuousLinearMap.ext fun v => ?_
  refine (p1by_B_inr (p1byTr ha hF) _ (zyPS q) v).trans ?_
  rw [hb, P1Bu1Tr.F4_one, zero_smul]
  rfl

end Neck

end GWMemoir
