import GWMemoir.P1Hz1

/-!
# The twist term on the chain of three spheres, II

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 49–52), Theorem 5.7
(p. 164), §4.3 (pp. 83–84) and (4.12) (p. 110), for genus `0`, `Q = ℙ¹ = S²`.

* `p1hzT_sum`: `s_A` is the sum of its five parts;
* **`p1hz_exists_twist`**: there is `s : E_c → F_c`, on every level `C^∞` into the next level, which
  represents `η ↦ s_A(η)`; no bound on the sections is needed;
* `p1hzOp`: this map; `p1hzOp_rep`; **`p1hzOp_lvl`**; `p1hzOp_plus`: it is of order zero;
* **`p1hzOp_near`**: when `A` is constant on the discs `|χ| ≤ e^{-2π(s₁ + 1)}` at the points of both
  nodes, the values of `s` are carried by `s ≤ s₀ + s₁` on the four necks;
* **`p1hzOp_rho`**: then `ρ_a (s x) = s x` for the gluing parameters `a = (a₁, a₂)` with
  `s₁ + 1 ≤ R(aⱼ)/2` at the nodes with `aⱼ ≠ 0`.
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

variable (A : P1hdTw chain3.X)

/-- The term of the twist `A` along `u₀`. -/
abbrev p1hzS (η : Section E2 chain3.X) : Form E2 chain3.X :=
  p1htS (X := chain3.X) p1NLoc A.c ntCentre3.fold η

/-- The term on the main sphere. -/
lemma p1hzS_0 (η : Section E2 chain3.X) : p1byCmp 0 (p1hzS A η) = p1hzSA A η := by
  refine funext fun y : S2 => ?_
  refine (p1hzS_cmp p1NLoc A.c ntCentre3.fold η 0 y).trans ?_
  have e : ntCentre3.fold ∘ NTSph.comp chain3.k 0 = fun y => y := funext p1ci_fold_main
  exact congrArg (fun u : S2 → S2 => p1htS (X := sphere3) p1NLoc (p1hhCmp A 0) u
    (fun y : S2 => η (NTSph.comp chain3.k 0 y)) y) e

/-- The term on the two other spheres. -/
lemma p1hzS_ghost (η : Section E2 chain3.X) {v : Fin (chain3.k + 1)} (hv : v ≠ 0) :
    p1byCmp v (p1hzS A η) = p1hzSG A v η := by
  refine funext fun y : S2 => ?_
  refine (p1hzS_cmp p1NLoc A.c ntCentre3.fold η v y).trans ?_
  have e : ntCentre3.fold ∘ NTSph.comp chain3.k v = fun _ => pt 2 := funext (p1ci_fold_ghost hv)
  exact congrArg (fun u : S2 → S2 => p1htS (X := sphere3) p1NLoc (p1hhCmp A v) u
    (fun y : S2 => η (NTSph.comp chain3.k v y)) y) e

/-- **The term is the sum of its parts.** -/
theorem p1hzT_sum (η : Section E2 chain3.X) :
    p1byMk (zwM (fun z => 1 - p1bu1Chi z ^ 2) (p1hzSA A η)) 0 0 +
      p1byMk (zwM (fun z => p1bu1Chi z ^ 2) (p1hzSA A η)) 0 0 +
      p1byMk 0 (zwM p1nsChit (p1hzSG A 1 η)) 0 +
      p1byMk 0 (zwM (fun z => 1 - p1nsChit z) (p1hzSG A 1 η)) 0 +
      p1byMk 0 0 (p1hzSG A 2 η) = p1hzS A η := by
  have key : ∀ (f : S2 → ℝ) (T : E2 →L[ℝ] E2) (z : S2), (1 - f z) • T + f z • T = T := fun f T z =>
    by
    rw [← add_smul, sub_add_cancel, one_smul]
  refine p1by_ext3 ?_ ?_ ?_
  · rw [p1hzS_0]
    refine funext fun z : S2 => ?_
    change (1 - p1bu1Chi z ^ 2) • p1hzSA A η z + p1bu1Chi z ^ 2 • p1hzSA A η z + 0 + 0 + 0 = _
    rw [add_zero, add_zero, add_zero]
    exact key (fun z => p1bu1Chi z ^ 2) _ z
  · rw [p1hzS_ghost A η (by decide)]
    refine funext fun z : S2 => ?_
    change 0 + 0 + p1nsChit z • p1hzSG A 1 η z + (1 - p1nsChit z) • p1hzSG A 1 η z + 0 = _
    rw [add_zero, add_zero, zero_add, add_comm]
    exact key p1nsChit _ z
  · rw [p1hzS_ghost A η (by decide)]
    refine funext fun z : S2 => ?_
    change 0 + 0 + 0 + 0 + p1hzSG A 2 η z = _
    rw [add_zero, add_zero, add_zero, zero_add]

/-- The term is anti-linear along `u₀`. -/
theorem p1hzS_antiOff (η : Section E2 chain3.X) :
    IsAntiOff jStd chain3.X ntCentre3.fold (p1hzS A η) := fun x _ =>
  p1htS_anti (X := chain3.X) p1NLoc A.c ntCentre3.fold η x (p1bu1_isUnit_NLoc _ _)

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)

include h1 in
/-- **The twist term is of order zero on the chain.** -/
theorem p1hz_exists_twist :
    ∃ s : (ntEuSc C) 0 → (ntFib C) 0, P1hoLvl (E := ntEuSc C) (F := ntFib C) univ s ∧
      ∀ (η : Section E2 chain3.X) (x : (ntEuSc C) 0),
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1 →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (p1hzS A η) (s x).1 := by
  obtain ⟨s1, k1, r1⟩ := p1hz_exists_A1 C A
  obtain ⟨s2, k2, r2⟩ := p1hz_exists_A2 C h1 A
  obtain ⟨s3, k3, r3⟩ := p1hz_exists_B1 C h1 A
  obtain ⟨s4, k4, r4⟩ := p1hz_exists_B2 C A
  obtain ⟨s5, k5, r5⟩ := p1hz_exists_C C A
  let I := p1ncbIncl (nt_isScSubspace_Eu C)
  let s : (ntEuSc C) 0 → (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0 := fun x =>
    s1 x.1 + s2 x.1 + s3 x.1 + s4 x.1 + s5 x.1
  have hs : P1hoLvl (E := ntEuSc C) (F := fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) univ s :=
    ((((k1.add k2).add k3).add k4).add k5).comp_op I (ScOperator.id _)
  have hr : ∀ (η : Section E2 chain3.X) (x : (ntEuSc C) 0),
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1 →
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (p1hzS A η) (s x) := by
    intro η x hr
    rw [← p1hzT_sum A η]
    exact (((((r1 η x.1 hr).add (r2 η x.1 hr)).add (r3 η x.1 hr)).add (r4 η x.1 hr)).add
      (r5 η x.1 hr))
  have hm : ∀ x, s x ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono := fun x => by
    obtain ⟨η, -, -, hη, -⟩ := (mem_ntEu_iff C).1 x.2
    exact formsSub_le jStd C.ntAtlas C.δ C.h0 C.hmono ⟨_, p1hzS_antiOff A η, hr η x hη⟩
  exact ⟨fun x => ⟨s x, hm x⟩, hs.cod (nt_formsDense C) hm, fun η x h => hr η x h⟩

/-- **The twist term `s_A : E_c → F_c`.** -/
def p1hzOp : (ntEuSc C) 0 → (ntFib C) 0 := (p1hz_exists_twist A C h1).choose

/-- On every level it is `C^∞` into the next level. -/
theorem p1hzOp_lvl : P1hoLvl (E := ntEuSc C) (F := ntFib C) univ (p1hzOp A C h1) :=
  (p1hz_exists_twist A C h1).choose_spec.1

/-- It represents `η ↦ s_A(η)`. -/
theorem p1hzOp_rep {η : Section E2 chain3.X} {x : (ntEuSc C) 0}
    (h : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1hzS A η) (p1hzOp A C h1 x).1 :=
  (p1hz_exists_twist A C h1).choose_spec.2 η x h

/-- It is of order zero. -/
theorem p1hzOp_plus : P1hoPlus univ (p1hzOp A C h1) := (p1hzOp_lvl A C h1).plus isOpen_univ

end Twist

/-! ## 2. The term is zero on the necks beyond `s₀ + s₁` -/

section Near

variable {A : P1hdTw chain3.X} (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)

/-- The term vanishes at a point of a component near which the family is constant. -/
lemma p1hzS_zero (η : Section E2 chain3.X) {v : Fin (chain3.k + 1)} {y : S2}
    (h : ∃ c₀, ∀ᶠ b in 𝓝 y, p1hhCmp A v b = c₀) : p1hzS A η (NTSph.comp chain3.k v y) = 0 := by
  obtain ⟨c₀, h⟩ := h
  exact (p1hzS_cmp p1NLoc A.c ntCentre3.fold η v y).trans
    (p1htS_of_const (X := sphere3) p1NLoc _ _ h)

/-- The family of the middle sphere is constant near `r(y)` when `A_B ∘ r` is near `y`. -/
lemma p1hz_const_R {y : S2} (h : ∃ c₀, ∀ᶠ b in 𝓝 y, p1hhCmp A 1 (rotS ntFlip b) = c₀) :
    ∃ c₀, ∀ᶠ b in 𝓝 (gwIso_R y), p1hhCmp A 1 b = c₀ := by
  obtain ⟨c₀, h⟩ := h
  refine ⟨c₀, ?_⟩
  have h2 : Tendsto (gwIso_R : S2 → S2) (𝓝 (gwIso_R y)) (𝓝 y) := by
    have := gwIso_R.continuous.tendsto (gwIso_R y)
    rwa [gwIso_R_R] at this
  filter_upwards [h2.eventually h] with b hb
  rwa [p1hh_flip_R] at hb

/-- **The term vanishes on the necks at the points with `s > s₁ + 1`.** -/
lemma p1hzS_polar {s₁ : ℝ} (hA : P1hhFlat A (p1hfRho s₁)) (η : Section E2 chain3.X)
    (o : Fin C.A.nn) {q : ℝ × ℝ} (hq : s₁ + 1 < q.1) :
    p1hzS A η (chain3.X.polar (C.A.hol o) q) = 0 := by
  have e : ((q.1 - C.A.s0 o + C.A.s0 o, q.2) : ℝ × ℝ) = q := by rw [sub_add_cancel]
  rcases p1bv_neck_cases C o with rfl | rfl | rfl | rfl
  · have h := p1ci_neck_pts_JA C (q.1 - C.A.s0 (p1csJA C), q.2)
    dsimp only at h
    rw [e] at h
    rw [h]
    exact p1hzS_zero η (p1ht_const_polar hA.fst true hq)
  · have h := p1ci_neck_pts_JB C (q.1 - C.A.s0 (p1csJB C), q.2)
    dsimp only at h
    rw [e] at h
    rw [h]
    exact p1hzS_zero η (p1ht_const_polar hA.fst false hq)
  · have h := p1ci_neck_pts_JB' C (q.1 - C.A.s0 (p1csJB' C), q.2)
    dsimp only at h
    rw [e, ← p1cs_R_symm] at h
    rw [h]
    exact p1hzS_zero η (p1hz_const_R (p1ht_const_polar hA.snd true hq))
  · have h := p1ci_neck_pts_JC C (q.1 - C.A.s0 (p1csJC C), q.2)
    dsimp only at h
    rw [e] at h
    rw [h]
    exact p1hzS_zero η (p1ht_const_polar hA.snd false hq)

/-- **The values of the twist term are carried by `s ≤ s₀ + s₁` on the necks.** -/
theorem p1hzOp_near {s₁ : ℝ} (hA : P1hhFlat A (p1hfRho s₁)) (x : (ntEuSc C) 0) :
    P1hoNear C s₁ (p1hzOp A C h1 x) := by
  obtain ⟨η, -, -, hη, -⟩ := (mem_ntEu_iff C).1 x.2
  have hr := p1hzOp_rep A C h1 hη
  intro j k
  have h := ntDownF_isFormRep C (ntNChi4_for C j) hr
  rw [← ntDnFB_zero] at h
  have key : ∀ (o : Fin C.A.nn) (q : ℝ × ℝ), C.A.s0 o + s₁ < q.1 →
      formNeckRep C.A o k (ntDownF ntCentre3 (ntNChi4 chain3 j) (p1hzS A η)) q = 0 := by
    intro o q hq
    have hz : p1hzS A η (chain3.X.polar (C.A.hol o) q) = 0 :=
      p1hzS_polar C hA η o (by linarith [C.hs0 o])
    have hz' : ntDownF ntCentre3 (ntNChi4 chain3 j) (p1hzS A η)
        (chain3.X.polar (C.A.hol o) q) = 0 := by
      refine (congrArg (fun T : E2 →L[ℝ] E2 => ntNChi4 chain3 j (chain3.X.polar (C.A.hol o) q) •
        (tangentCoordChange 𝓘(ℝ, E2) (ntCentre3.fold (chain3.X.polar (C.A.hol o) q)) (pt 2 : S2)
          (ntCentre3.fold (chain3.X.polar (C.A.hol o) q))).comp T) hz).trans ?_
      rw [ContinuousLinearMap.comp_zero, smul_zero]
    unfold formNeckRep NodalSurface.formInPolar
    refine (congrArg (fun T : E2 →L[ℝ] E2 => Real.smoothTransition (q.1 - C.A.s0 o) *
      crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) (T _))) hz').trans ?_
    change Real.smoothTransition (q.1 - C.A.s0 o) * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
      (pt 2 : S2) (pt 2 : S2) (0 : E2)) = 0
    rw [map_zero, map_zero, mul_zero]
  refine ⟨?_, ?_⟩
  · filter_upwards [h.2 (ntNodeX C.A j) k] with q hq hI
    exact hq.trans (key _ q hI)
  · filter_upwards [h.2 (ntNodeY C.A j) k] with q hq hI
    exact hq.trans (key _ q hI)

/-- **`ρ_a (s_A x) = s_A x`** for the gluing parameters with `s₁ + 1 ≤ R(aⱼ)/2` at the nodes with
`aⱼ ≠ 0`. -/
theorem p1hzOp_rho {s₁ : ℝ} (hA : P1hhFlat A (p1hfRho s₁)) (a : Fin chain3.k → ℂ)
    (hR : ∀ j, a j ≠ 0 → s₁ + 1 ≤ glLength (a j) / 2) (x : (ntEuSc C) 0) :
    p1b3Rho C a 0 (p1hzOp A C h1 x) = p1hzOp A C h1 x :=
  p1ho_rho_fixed C a hR (p1hzOp_near C h1 hA x)

end Near

end GWMemoir
