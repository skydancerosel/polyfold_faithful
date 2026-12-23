import GWMemoir.P1Ht4
import GWMemoir.P1Hf3
import GWMemoir.P1CptFam

/-!
# The twist term on the tree chart `S² ∪ S²`, II

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 49–52), Theorem 5.7
(p. 164), §4.3 (pp. 83–84) and (4.12) (p. 110), for genus `0`, `Q = ℙ¹ = S²`.

* `p1htT_sum`: `s_A` is the sum of its three parts;
* **`p1ht_exists_twist`**: there is `s : E_c → F_c`, on every level `C^∞` into the next level, which
  represents `η ↦ s_A(η)`; no bound on the sections is needed;
* `p1htOp`: this map; `p1htOp_rep`; **`p1htOp_lvl`**; `p1htOp_plus`: it is of order zero;
* **`p1htOp_near`**: when `A` is constant on the discs `|χ| ≤ e^{-2π(s₁ + 1)}`, the values of `s`
  are carried by `s ≤ s₀ + s₁` on the necks;
* **`p1htOp_rho`**: then `ρ_a (s x) = s x` for the gluing parameters with `s₁ + 1 ≤ R(a)/2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The term as a map from `E_c` to `F_c` -/

section Twist

/-- **The term is the sum of its parts.** -/
theorem p1htT_sum (A : P1hdTw twoSpheres) (η : Section E2 twoSpheres) :
    p1htT1 A η + p1htT2 A true η + p1htT2 A false η =
      p1htS (X := twoSpheres) p1NLoc A.c p1NFold η := by
  have hb : (false : Bool) ≠ true := Bool.false_ne_true
  funext x
  rcases x with y | y
  · have e1 : p1htT1 A η (t4kkι true y) = (1 - p1bu1Chi y ^ 2) •
        p1htS (X := sphere3) p1NLoc (A.c ∘ t4kkι true) (p1NFold ∘ t4kkι true) (η ∘ t4kkι true) y :=
      p1bu1Ext_same true _ y
    have e2 : p1htT2 A true η (t4kkι true y) = (p1bu1Chi y ^ 2) •
        p1htS (X := sphere3) p1NLoc (A.c ∘ t4kkι true) (p1NFold ∘ t4kkι true) (η ∘ t4kkι true) y :=
      p1bu1Ext_same true _ y
    have e3 : p1htT2 A false η (t4kkι true y) = 0 := p1bu1Ext_other hb.symm _ y
    change p1htT1 A η (t4kkι true y) + p1htT2 A true η (t4kkι true y) +
      p1htT2 A false η (t4kkι true y) = _
    rw [e1, e2, e3, add_zero, ← add_smul, sub_add_cancel, one_smul]
    exact (p1ht_S_side p1NLoc A.c p1NFold η true y).symm
  · have e1 : p1htT1 A η (t4kkι false y) = 0 := p1bu1Ext_other hb _ y
    have e2 : p1htT2 A true η (t4kkι false y) = 0 := p1bu1Ext_other hb _ y
    have e3 : p1htT2 A false η (t4kkι false y) = (1 : ℝ) •
        p1htS (X := sphere3) p1NLoc (A.c ∘ t4kkι false) (p1NFold ∘ t4kkι false)
          (η ∘ t4kkι false) y := p1bu1Ext_same false _ y
    change p1htT1 A η (t4kkι false y) + p1htT2 A true η (t4kkι false y) +
      p1htT2 A false η (t4kkι false y) = _
    rw [e1, e2, e3, zero_add, zero_add, one_smul]
    exact (p1ht_S_side p1NLoc A.c p1NFold η false y).symm

/-- The term is anti-linear along `u₀`. -/
theorem p1htS_antiOff (A : P1hdTw twoSpheres) (η : Section E2 twoSpheres) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold
      (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η : Form E2 sphTree2.X) := by
  intro x _
  have h := p1htS_anti (X := twoSpheres) p1NLoc A.c p1NFold η x (p1bu1_isUnit_NLoc _ _)
  rw [show ntCentre2.fold = p1NFold from ntCentre2_fold]
  exact h

variable (C : NTChart sphTree2 ntCentre2) (A : P1hdTw twoSpheres)

/-- **The twist term is of order zero on the tree chart.** -/
theorem p1ht_exists_twist :
    ∃ s : (ntEuSc C) 0 → (ntFib C) 0, P1hoLvl (E := ntEuSc C) (F := ntFib C) univ s ∧
      ∀ (η : Section E2 twoSpheres) (x : (ntEuSc C) 0),
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (η : Section E2 sphTree2.X) x.1 →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η : Form E2 sphTree2.X) (s x).1 := by
  obtain ⟨s1, h1, r1⟩ := p1ht_exists_term1 C A
  obtain ⟨s2, h2, r2⟩ := p1ht_exists_term2 C A true
  obtain ⟨s3, h3, r3⟩ := p1ht_exists_term2 C A false
  let I := p1ncbIncl (nt_isScSubspace_Eu C)
  let s : (ntEuSc C) 0 → (fibreBlocks C.A C.δ C.h0 C.hmono) 0 := fun x =>
    s1 x.1 + s2 x.1 + s3 x.1
  have hs : P1hoLvl (E := ntEuSc C) (F := fibreBlocks C.A C.δ C.h0 C.hmono) univ s :=
    ((h1.add h2).add h3).comp_op I (ScOperator.id _)
  have hr : ∀ (η : Section E2 twoSpheres) (x : (ntEuSc C) 0),
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (η : Section E2 sphTree2.X) x.1 →
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η : Form E2 sphTree2.X) (s x) := by
    intro η x hr
    rw [← p1htT_sum A η]
    exact ((r1 η x.1 hr).add (r2 η x.1 hr)).add (r3 η x.1 hr)
  have hm : ∀ x, s x ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono := fun x => by
    obtain ⟨η, -, -, hη, -⟩ := (mem_ntEu_iff C).1 x.2
    exact formsSub_le jStd C.ntAtlas C.δ C.h0 C.hmono ⟨_, p1htS_antiOff A η, hr η x hη⟩
  exact ⟨fun x => ⟨s x, hm x⟩, hs.cod (nt_formsDense C) hm, fun η x h => hr η x h⟩

/-- **The twist term `s_A : E_c → F_c`.** -/
def p1htOp : (ntEuSc C) 0 → (ntFib C) 0 := (p1ht_exists_twist C A).choose

/-- On every level it is `C^∞` into the next level. -/
theorem p1htOp_lvl : P1hoLvl (E := ntEuSc C) (F := ntFib C) univ (p1htOp C A) :=
  (p1ht_exists_twist C A).choose_spec.1

/-- It represents `η ↦ s_A(η)`. -/
theorem p1htOp_rep {η : Section E2 twoSpheres} {x : (ntEuSc C) 0}
    (h : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (η : Section E2 sphTree2.X) x.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η : Form E2 sphTree2.X) (p1htOp C A x).1 :=
  (p1ht_exists_twist C A).choose_spec.2 η x h

/-- It is of order zero. -/
theorem p1htOp_plus : P1hoPlus univ (p1htOp C A) := (p1htOp_lvl C A).plus isOpen_univ

end Twist

/-! ## 2. The term is zero on the necks beyond `s₀ + s₁` -/

section Near

variable (C : NTChart sphTree2 ntCentre2) {A : P1hdTw twoSpheres}

/-- The family is locally constant at the points `σ(s, t)` with `s > s₁ + 1`. -/
lemma p1ht_const_polar {s₁ : ℝ} (hA : P1hfFlat A (p1hfRho s₁)) (b : Bool) {q : ℝ × ℝ}
    (hq : s₁ + 1 < q.1) : ∃ c₀, ∀ᶠ y in 𝓝 (nodeU_chart.symm (expPolar q)),
      (A.c ∘ t4kkι b) y = c₀ := by
  set z := nodeU_chart.symm (expPolar q) with hz
  have hzs : z ∈ nodeU_chart.source := nodeU_chart.map_target (p1cf_chi_target _)
  have hn : ‖nodeU_chart z‖ < p1hfRho s₁ := by
    rw [hz, nodeSa_chi_chi_symm, norm_expPolar, p1hfRho]
    refine Real.exp_lt_exp.2 ?_
    nlinarith [Real.pi_pos]
  have hev1 : ∀ᶠ y in 𝓝 z, y ∈ nodeU_chart.source := nodeU_chart.open_source.mem_nhds hzs
  have hev : ∀ᶠ y in 𝓝 z, y ∈ nodeU_chart.source ∧ ‖nodeU_chart y‖ < p1hfRho s₁ :=
    hev1.and ((nodeU_chart.continuousAt hzs).norm.eventually (gt_mem_nhds hn))
  refine ⟨A.c (Sum.inl (pt 2)), ?_⟩
  filter_upwards [hev] with y hy
  have hy' := (nodeSa_mem_chi_source_iff y).1 hy.1
  cases b
  exacts [hA.ghost y hy' hy.2.le, hA.main y hy' hy.2.le]

/-- The form `s_A(η)` is zero at these points. -/
lemma p1ht_S_polar {s₁ : ℝ} (hA : P1hfFlat A (p1hfRho s₁)) (η : Section E2 twoSpheres) (b : Bool)
    {q : ℝ × ℝ} (hq : s₁ + 1 < q.1) :
    p1htS (X := twoSpheres) p1NLoc A.c p1NFold η (t4kkι b (nodeU_chart.symm (expPolar q))) = 0 := by
  obtain ⟨c₀, h⟩ := p1ht_const_polar hA b hq
  exact (p1ht_S_side p1NLoc A.c p1NFold η b _).trans
    (p1htS_of_const (X := sphere3) p1NLoc _ _ h)

/-- **The values of the twist term are carried by `s ≤ s₀ + s₁` on the necks.** -/
theorem p1htOp_near {s₁ : ℝ} (hA : P1hfFlat A (p1hfRho s₁)) (x : (ntEuSc C) 0) :
    P1hoNear C s₁ (p1htOp C A x) := by
  obtain ⟨η, -, -, hη, -⟩ := (mem_ntEu_iff C).1 x.2
  have hr := p1htOp_rep C A hη
  intro j k
  have h := ntDownF_isFormRep C (ntNChi4_for C j) hr
  rw [← ntDnFB_zero] at h
  have key : ∀ (o : Fin C.A.nn) (b : Bool), (∀ q : ℝ × ℝ, sphTree2.X.polar (C.A.hol o) q =
      t4kkι b (nodeU_chart.symm (expPolar q))) →
      ∀ q : ℝ × ℝ, C.A.s0 o + s₁ < q.1 → formNeckRep C.A o k (ntDownF ntCentre2 (ntNChi4 sphTree2 j)
        (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η : Form E2 sphTree2.X)) q = 0 := by
    intro o b ho q hq
    have hz : (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η : Form E2 sphTree2.X)
        (sphTree2.X.polar (C.A.hol o) q) = 0 := by
      rw [ho q]
      exact p1ht_S_polar hA η b (by linarith [C.hs0 o])
    have hz' : ntDownF ntCentre2 (ntNChi4 sphTree2 j)
        (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η : Form E2 sphTree2.X)
          (sphTree2.X.polar (C.A.hol o) q) = 0 := by
      refine (congrArg (fun T : E2 →L[ℝ] E2 => ntNChi4 sphTree2 j (sphTree2.X.polar (C.A.hol o) q) •
        (tangentCoordChange 𝓘(ℝ, E2) (ntCentre2.fold (sphTree2.X.polar (C.A.hol o) q)) (pt 2 : S2)
          (ntCentre2.fold (sphTree2.X.polar (C.A.hol o) q))).comp T) hz).trans ?_
      rw [ContinuousLinearMap.comp_zero, smul_zero]
    unfold formNeckRep NodalSurface.formInPolar
    refine (congrArg (fun T : E2 →L[ℝ] E2 => Real.smoothTransition (q.1 - C.A.s0 o) *
      crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) (T _))) hz').trans ?_
    change Real.smoothTransition (q.1 - C.A.s0 o) * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
      (pt 2 : S2) (pt 2 : S2) (0 : E2)) = 0
    rw [map_zero, map_zero, mul_zero]
  obtain rfl := p1nb_fin_eq j
  refine ⟨?_, ?_⟩
  · filter_upwards [h.2 (ntNodeX C.A p1nbJ) k] with q hq hI
    exact hq.trans (key _ true (g3t_polar_inl C (g3t_nodeX C)) q hI)
  · filter_upwards [h.2 (ntNodeY C.A p1nbJ) k] with q hq hI
    exact hq.trans (key _ false (g3t_polar_inr C (g3t_nodeY C)) q hI)

/-- **`ρ_a (s_A x) = s_A x`** for the gluing parameters with `s₁ + 1 ≤ R(a)/2`. -/
theorem p1htOp_rho {s₁ : ℝ} (hA : P1hfFlat A (p1hfRho s₁)) (a : Fin sphTree2.k → ℂ)
    (hR : ∀ j, a j ≠ 0 → s₁ + 1 ≤ glLength (a j) / 2) (x : (ntEuSc C) 0) :
    p1b3Rho C a 0 (p1htOp C A x) = p1htOp C A x :=
  p1ho_rho_fixed C a hR (p1htOp_near C hA x)

end Near

end GWMemoir
