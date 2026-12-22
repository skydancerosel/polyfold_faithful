import GWMemoir.P1Inp41

/-!
# The pairs of values reached by a corner chart over `a₂ = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (corner charts) and
Theorem 1.12 (three marked points, degree 1: compactness near the small diagonal).

A configuration with exactly two equal values is `(x, y, y)`, `x ≠ y`, in the order of the corner
`τ_m` whose first value is the third one.  For a chart `C` on the chain, a centre `κ` and a radius
`r`, `p1ijWC C κ r` is the set of pairs `(x, y)` which are on the diagonal or for which `(x, y, y)`
lies in the corner domain `P1cptCGood (κ₀, κ₁)` with parameters `w = p1intHit κ (κ₀, q)` and
`(a₁, a₂)` in the range of the points `(a, π_a V(w, a))` of the chart of radius `r`.

* **`p1ijWC_mem_nhds`**: `p1ijWC C κ r` is a neighbourhood of `(κ₂, κ₂)` for `r > 0`;
* `P1IjNear D`: the pairs at distance `< 4 ε_N` are reached at every corner by the corner charts
  of the family `D`;
* `p1ij_sm_of`, `p1ij_continuousAt_VW_of`, `p1ij_continuousAt_X_of`: the range of the parameters is
  open and the points depend continuously on them;
* **`p1ij_univ_near`**: near `(x, y, y)`, `(x, y) ∈ p1ijWC`, `x ≠ y`, the classes of the zeros of
  `C_{m,j}` with the values `P` in the order of `τ_m` depend continuously on `P`;
* **`p1ij_exN`**, **`p1ij_contN`**: the existence of the zeros and the continuity of `Θ_N` at the
  configurations with two values at distance `< 4 ε_N`; **`p1ij_nodal`**: `P1IjNodal` from
  `P1IjNear D`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

/-! ## 1. The points near an arbitrary parameter -/

section Pts

variable (C : NTChart chain3 ntCentre3) {m₁ : ℝ} (hR : P1cecRad C.A m₁)

/-- The point `(a, π_a V(w, a))` for a chart `C` on the chain. -/
def p1ijXC (w : Fin 4 → ℝ) (a : ℂ × ℂ) : (parDom (ℂ × ℂ) (ntEuSc C)) 0 :=
  (a, ntProj C isCutoff_stdCutoff (p1ccrPar a) (p1ijVW C isCutoff_stdCutoff hR w a))

variable {C} {w₀ : Fin 4 → ℝ} {a₀ : ℂ × ℂ}

/-- The range of the parameters is open. -/
theorem p1ij_sm_of (h : P1ijSm C isCutoff_stdCutoff hR w₀ a₀) :
    ∀ᶠ p in 𝓝 (w₀, a₀), P1ijSm C isCutoff_stdCutoff hR p.1 p.2 := by
  have hV : ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => ‖(p1ijV C isCutoff_stdCutoff hR p.2).1‖)
      (w₀, a₀) :=
    (continuous_subtype_val.continuousAt.comp (ContinuousAt.comp
      (g := p1ijV C isCutoff_stdCutoff hR) (f := Prod.snd)
      (continuousAt_p1ijV C isCutoff_stdCutoff hR h.h₁ h.h₂) continuousAt_snd)).norm
  filter_upwards [continuousAt_fst.norm.eventually_lt_const
      (show ‖((w₀, a₀) : (Fin 4 → ℝ) × (ℂ × ℂ)).1‖ < _ from h.w), hV.eventually_lt_const h.V,
    (continuous_fst.comp continuous_snd).continuousAt.norm.eventually_lt_const
      (show ‖((w₀, a₀) : (Fin 4 → ℝ) × (ℂ × ℂ)).2.1‖ < _ from h.h₁),
    (continuous_snd.comp continuous_snd).continuousAt.norm.eventually_lt_const
      (show ‖((w₀, a₀) : (Fin 4 → ℝ) × (ℂ × ℂ)).2.2‖ < _ from h.h₂)] with p h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- `V(w, a)` is continuous on the range of the parameters. -/
theorem p1ij_continuousAt_VW_of (hσ : P1gcSig C) (h : P1ijSm C isCutoff_stdCutoff hR w₀ a₀) :
    ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => p1ijVW C isCutoff_stdCutoff hR p.1 p.2)
      (w₀, a₀) := by
  have hV : ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => (p1ijV C isCutoff_stdCutoff hR p.2).1)
      (w₀, a₀) :=
    continuous_subtype_val.continuousAt.comp (ContinuousAt.comp
      (g := p1ijV C isCutoff_stdCutoff hR) (f := Prod.snd)
      (continuousAt_p1ijV C isCutoff_stdCutoff hR h.h₁ h.h₂) continuousAt_snd)
  have hb : ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => p1ijVb C isCutoff_stdCutoff hR p.1 p.2)
      (w₀, a₀) :=
    (contDiff_mcPhiL (mcMobN C p1inuFamT) 0).continuous.continuousAt.comp
      (continuousAt_fst.prodMk hV)
  have key : ContinuousAt
      (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => (p1ijVW C isCutoff_stdCutoff hR p.1 p.2).1) (w₀, a₀) := by
    refine hb.congr ?_
    filter_upwards [p1ij_sm_of hR h] with p hp
    exact (p1ijVW_val C hσ isCutoff_stdCutoff hR hp).symm
  rw [Metric.continuousAt_iff] at key ⊢
  intro ε hε
  obtain ⟨d, hd, h⟩ := key ε hε
  exact ⟨d, hd, fun {x} hx => h hx⟩

/-- The points are continuous on the range of the parameters, for `|a| < p1invRa C`. -/
theorem p1ij_continuousAt_X_of (hσ : P1gcSig C) (h : P1ijSm C isCutoff_stdCutoff hR w₀ a₀)
    (ha : ‖a₀‖ < p1invRa C) :
    ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => p1ijXC C hR p.1 p.2) (w₀, a₀) := by
  have hV := p1ij_continuousAt_VW_of hR hσ h
  have hmem : ((p1ccrPar a₀, p1ijVW C isCutoff_stdCutoff hR w₀ a₀) :
      (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0) ∈
      parU (Fin chain3.k → ℂ) (ntEuSc C) (ntSpA1 C) := by
    change ‖p1ccrPar a₀‖ < ntSpA1 C
    rw [LinearIsometryEquiv.norm_map]
    exact ha.trans_le (min_le_left _ _)
  have hP : ContinuousAt (fun p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0 =>
      ntProj C isCutoff_stdCutoff p.1 p.2)
      (p1ccrPar a₀, p1ijVW C isCutoff_stdCutoff hR w₀ a₀) :=
    ((ntProj_isScSmooth C isCutoff_stdCutoff 0).isSc0.continuousOn_base).continuousAt
      (isOpen_parU.mem_nhds hmem)
  have hf : ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) =>
      ((p1ccrPar p.2, p1ijVW C isCutoff_stdCutoff hR p.1 p.2) :
        (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0)) (w₀, a₀) :=
    (p1ccrPar.continuous.comp continuous_snd).continuousAt.prodMk hV
  have h2 : ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => ntProj C isCutoff_stdCutoff
      (p1ccrPar p.2) (p1ijVW C isCutoff_stdCutoff hR p.1 p.2)) (w₀, a₀) :=
    ContinuousAt.comp (g := fun p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0 =>
        ntProj C isCutoff_stdCutoff p.1 p.2)
      (f := fun p : (Fin 4 → ℝ) × (ℂ × ℂ) =>
        ((p1ccrPar p.2, p1ijVW C isCutoff_stdCutoff hR p.1 p.2) :
          (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0)) hP hf
  exact continuousAt_snd.prodMk h2

/-- The parameters whose point lies in the chart of radius `r`. -/
def P1ijRg (r : ℝ) (p : (Fin 4 → ℝ) × (ℂ × ℂ)) : Prop :=
  P1ijSm C isCutoff_stdCutoff hR p.1 p.2 ∧ ‖p.2‖ < p1invRa C ∧ ‖(p1ijXC C hR p.1 p.2).2‖ < r

theorem p1ij_rg_open (hσ : P1gcSig C) {r : ℝ} {p₀ : (Fin 4 → ℝ) × (ℂ × ℂ)}
    (h : P1ijRg hR r p₀) : ∀ᶠ p in 𝓝 p₀, P1ijRg hR r p := by
  obtain ⟨h1, h2, h3⟩ := h
  have hn : ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => ‖(p1ijXC C hR p.1 p.2).2‖) p₀ :=
    (continuousAt_snd.comp (f := fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => p1ijXC C hR p.1 p.2)
      (p1ij_continuousAt_X_of hR hσ h1 h2)).norm
  filter_upwards [p1ij_sm_of hR h1, continuousAt_snd.norm.eventually_lt_const h2,
    hn.eventually_lt_const h3] with p e1 e2 e3
  exact ⟨e1, e2, e3⟩

/-- At `(w, (0, a₂))` the range is `‖w‖ < mmRad`, `‖ζ_w‖ < r`, `|a₂| < p1invRa C`. -/
theorem p1ij_rg_zero (hσ : P1gcSig C) {r : ℝ} {a₂ : ℂ} (ha : ‖a₂‖ < p1invRa C)
    (hw : ‖w₀‖ < mmRad C p1inuFamT) (hz : ‖p1invZC C w₀‖ < r) : P1ijRg hR r (w₀, (0, a₂)) := by
  have hS := (p1ij_eventually_sm C isCutoff_stdCutoff hR (ha.trans_le (p1invRa_le_half C))
    hw).self_of_nhds
  have ha' : ‖((0 : ℂ), a₂)‖ < p1invRa C := by rw [p1inv_norm_pair]; exact ha
  refine ⟨hS, ha', ?_⟩
  have e2 : (p1ijXC C hR w₀ (0, a₂)).2 = p1invEtaC C hσ hw := by
    rw [p1ijXC, p1ijVW_zero C hσ isCutoff_stdCutoff hR hS]
    exact p1invZC_core C hσ hw isCutoff_stdCutoff
      (by rw [LinearIsometryEquiv.norm_map]; exact ha'.trans_le (min_le_left _ _))
  change ‖(p1ijXC C hR w₀ (0, a₂)).2‖ < r
  rw [e2]; exact hz

end Pts

/-! ## 2. The pairs reached at a centre -/

section Reach

variable (C : NTChart chain3 ntCentre3) (c : p1Conf3)

/-- The parameters of a configuration `P` in the order of a corner, at the centre `c`. -/
def p1ijF (P : S2 × S2 × S2) : (Fin 4 → ℝ) × (ℂ × ℂ) :=
  (p1intHit c (p1Pt c 0, p1cptCQ (p1Pt c 0, p1Pt c 1) P), p1cptCA (p1Pt c 0, p1Pt c 1) P)

/-- **The configurations read by the chart `C` at the centre `c` with the radius `r`.** -/
def P1ijAt (r : ℝ) (P : S2 × S2 × S2) : Prop :=
  P1cptCGood (p1Pt c 0, p1Pt c 1) P ∧
    P1inxHitDom c (p1Pt c 0, p1cptCQ (p1Pt c 0, p1Pt c 1) P) ∧
    ∃ (m₁ : ℝ) (hR : P1cecRad C.A m₁), P1ijRg hR r (p1ijF c P)

/-- **The pairs of values reached at the centre `c`**: the diagonal and the pairs `(x, y)` with
`P1ijAt C c r (x, y, y)`. -/
def p1ijWC (r : ℝ) : Set (S2 × S2) := {q | q.1 ≠ q.2 → P1ijAt C c r (q.1, q.2, q.2)}

/-- **`p1ijWC C c r` is a neighbourhood of `(c₂, c₂)`** for `r > 0`. -/
theorem p1ijWC_mem_nhds (hσ : P1gcSig C) {r : ℝ} (hr : 0 < r) :
    p1ijWC C c r ∈ 𝓝 (p1Pt c 2, p1Pt c 2) := by
  obtain ⟨m₁, hR⟩ := exists_p1cecRad C.hG
  have hq : p1Pt c 2 ∈ p1invUC C c r := mem_of_mem_nhds (p1invUC_mem_nhds C c hr)
  obtain ⟨i, hi, -⟩ := p1cpt_anchor_exists (p1Pt c 2) (p1Pt c 2)
  obtain ⟨j, hj, hji⟩ := p1cpt_anchor_exists (p1Pt c 2) (pt i)
  have hQ : (pt i, pt j, p1Pt c 2) ∈ p1Conf3 := ⟨Ne.symm hji, hi, hj⟩
  have hC0 : p1ccnC 0 (1, 0, 0) = 1 := by rw [p1ij_C_zero']; ring
  have hR0 : p1ijR0 (1, 0, 0) = 0 := by
    rw [p1ijR0, p1ij_W_zero]; simp
  obtain ⟨e, hFc, hE⟩ := p1ij_par (p1ij_hitDom_of_mem hq) hQ
    (by rw [hC0]; exact one_ne_zero) (by rw [hR0, norm_zero]; exact nodeDef212_r0_pos)
  set F := p1ijPar c i j e with hF
  set q₀ := p1Pt c 2 with hq₀
  have hF0 : F (q₀, 0, (1, 0, 0)) = (p1intHit c (p1Pt c 0, q₀), (0, 0)) := by
    have h := (hE.self_of_nhds.2.1 rfl).1
    rw [h]; change (_, ((0 : ℂ), nodeDef212_ccInv (p1ijR0 (1, 0, 0)))) = _
    rw [hR0, p1cpt_ccInv_zero]
  have hrg : ∀ᶠ y in 𝓝 (q₀, (0 : ℂ), ((1 : ℂ), (0 : ℂ), (0 : ℂ))), P1ijRg hR r (F y) := by
    have h := hFc.tendsto
    rw [hF0] at h
    exact h.eventually (p1ij_rg_open hR hσ (p1ij_rg_zero hR hσ
      (by rw [norm_zero]; exact p1invRa_pos C) hq.1 hq.2.1))
  -- the parameters of a pair
  set G : S2 × S2 → S2 × ℂ × (ℂ × ℂ × ℂ) := fun q =>
    (q.2, nodeU_chart (p1cfMobInv (pt i, pt j, q.2) q.1), (1, 0, 0)) with hG
  have hQc : Continuous fun q : S2 × S2 => ((pt i : S2), (pt j : S2), q.2) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_snd)
  have hne : q₀ ≠ p1cfMob (pt i, pt j, q₀) (-pt 2) := by
    intro h
    have h2 := (p1cpt_mob_pt _ hQ).2.2
    exact pt_ne_neg 2 (p1cpt_mob_injective hQ (h2.trans h))
  have hchi : ContinuousAt (fun q : S2 × S2 =>
      nodeU_chart (p1cfMobInv (pt i, pt j, q.2) q.1)) (q₀, q₀) :=
    ContinuousAt.comp (g := fun x : (S2 × S2 × S2) × S2 => nodeU_chart (p1cfMobInv x.1 x.2))
      (f := fun q : S2 × S2 => (((pt i : S2), (pt j : S2), q.2), q.1))
      (p1cpt_continuousAt_chiInv hQ hne) (hQc.prodMk continuous_fst).continuousAt
  have hG0 : G (q₀, q₀) = (q₀, 0, (1, 0, 0)) := by
    have h : p1cfMobInv (pt i, pt j, q₀) q₀ = pt 2 := by
      have h := p1cpt_mobInv_eq hQ (pt 2)
      rwa [(p1cpt_mob_pt _ hQ).2.2] at h
    simp only [hG, h, p1cf_chi_pt2]
  have hGt : Tendsto G (𝓝 (q₀, q₀)) (𝓝 (q₀, 0, (1, 0, 0))) := by
    have h : ContinuousAt G (q₀, q₀) :=
      continuous_snd.continuousAt.prodMk (hchi.prodMk continuousAt_const)
    have := h.tendsto; rwa [hG0] at this
  have hQe : ∀ᶠ q : S2 × S2 in 𝓝 (q₀, q₀), (pt i, pt j, q.2) ∈ p1Conf3 :=
    hQc.continuousAt.eventually (p1Conf3.isOpen.mem_nhds hQ)
  have hnee : ∀ᶠ q : S2 × S2 in 𝓝 (q₀, q₀), q.1 ≠ p1cfMob (pt i, pt j, q.2) (-pt 2) := by
    have h2 : ContinuousAt (fun q : S2 × S2 => p1cfMob (pt i, pt j, q.2) (-pt 2)) (q₀, q₀) :=
      ContinuousAt.comp (g := fun x : (S2 × S2 × S2) × S2 => p1cfMob x.1 x.2)
        (f := fun q : S2 × S2 => (((pt i : S2), (pt j : S2), q.2), -pt 2))
        (p1cf_continuousAt_mob hQ _) (hQc.prodMk continuous_const).continuousAt
    exact (continuous_fst.continuousAt.prodMk h2).eventually
      (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hne)
  filter_upwards [hGt.eventually hrg, hGt.eventually hE, hQe, hnee] with q e1 ⟨e2, _, e3⟩ e4 e5 e6
  have hx : p1cfMob (pt i, pt j, q.2)
      (nodeU_chart.symm (nodeU_chart (p1cfMobInv (pt i, pt j, q.2) q.1))) = q.1 := by
    exact p1cpt_mob_chi e4 e5
  have hy := (p1cpt_mob_pt _ e4).2.2
  have hcf : p1ijCf i j (G q) = (q.1, q.2, q.2) := by
    simp only [p1ijCf, hG, p1ccnP, mul_one, mul_zero, nodeSa_chi_symm_zero, hy, hx]
  have ht : (G q).2.1 ≠ 0 := by
    intro h
    apply e6
    change nodeU_chart (p1cfMobInv (pt i, pt j, q.2) q.1) = 0 at h
    rw [h, nodeSa_chi_symm_zero, hy] at hx
    exact hx.symm
  obtain ⟨-, -, hgd, hA⟩ := e3 ht
  rw [hcf] at hgd hA
  have hFq : p1ijF c (q.1, q.2, q.2) = F (G q) := by
    refine Prod.ext ?_ hA
    change p1intHit c (p1Pt c 0, p1cptCQ _ (q.1, q.2, q.2)) =
      p1intHit c (p1Pt c 0, p1cptCQ _ (p1ijCf i j (G q)))
    rw [hcf]
  refine ⟨hgd, ?_, m₁, hR, by rw [hFq]; exact e1⟩
  have h := e2
  rw [p1ijQn, hcf] at h
  exact h

/-- The parameters are continuous at a configuration of the chart. -/
theorem p1ij_continuousAt_F {r : ℝ} {P : S2 × S2 × S2} (h : P1ijAt C c r P) :
    ContinuousAt (p1ijF c) P := by
  obtain ⟨hg, hd, -⟩ := h
  have hO := (p1cpt_C_isOpen (p1Pt c 0, p1Pt c 1)).mem_nhds hg
  obtain ⟨cA, cQ⟩ := p1cpt_C_continuousOn (p1Pt c 0, p1Pt c 1)
  exact (ContinuousAt.comp (g := p1intHit c)
    (f := fun P => (p1Pt c 0, p1cptCQ (p1Pt c 0, p1Pt c 1) P)) (continuousAt_p1inxHit hd)
    (continuousAt_const.prodMk (cQ.continuousAt hO))).prodMk (cA.continuousAt hO)

/-- The three values at the parameters of a configuration of the chart. -/
theorem p1ij_F_val {P : S2 × S2 × S2} (hg : P1cptCGood (p1Pt c 0, p1Pt c 1) P)
    (hd : P1inxHitDom c (p1Pt c 0, p1cptCQ (p1Pt c 0, p1Pt c 1) P)) :
    (p1ijF c P).2.1 ≠ 0 ∧ p1ijVal c (p1ijF c P) = P := by
  obtain ⟨hA0, -, -, hconf, v1, v2, v3, -, -⟩ := p1cpt_C_invert hg
  have hmob : ∀ z, p1Mob (p1intQ c (p1inuPT (p1ijF c P).1)) z =
      p1cfMob (p1cptCm (p1Pt c 0, p1Pt c 1) P) z := fun z => p1iny_mob_intQ hd z
  refine ⟨hA0, ?_⟩
  rw [p1ijVal, hmob, hmob, hmob]
  exact Prod.ext v1 (Prod.ext v2 v3)

end Reach

/-! ## 3. The zeros and `Θ_N` near the small diagonal -/

lemma p1ij_NP_CP (s : Fin 3) : ∃ m : Fin 3, ∀ X Y : S2,
    p1cptCP m (p1insNPinv s (X, Y, Y)) = (X, Y, Y) := by
  fin_cases s
  · exact ⟨2, fun _ _ => rfl⟩
  · exact ⟨1, fun _ _ => rfl⟩
  · exact ⟨0, fun _ _ => rfl⟩

section Near

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The corner charts of the family reach the pairs of values near the diagonal**: for every
corner `m` and all `x`, `y` with `d(x, y) < 4 ε_N` there is a corner chart `C_{m,j}` with
`(x, y) ∈ p1ijWC D.CC κ_{m,j} r_{m,j}`. -/
def P1IjNear : Prop :=
  ∀ (m : Fin 3) (X Y : S2), dist X Y < 4 * D.εN →
    ∃ j : Fin nC, (X, Y) ∈ p1ijWC D.CC (D.κC m j) (D.rC m j)

variable (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)
  (hσ : P1gcSig D.CC)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)
local notation "ThN" => p1insThN D In h322 N hT k' δ'

include hσ in
/-- **The classes of `C_{m,j}` near a configuration of the chart**: a map `cl` into the orbit
space, continuous at `P₀`, whose values near `P₀` are the classes of zeros `x` with
`p1cptCP m (ev x) = P`. -/
theorem p1ij_univ_near (m : Fin 3) (jC : Fin nC) {P₀ : S2 × S2 × S2}
    (h : P1ijAt D.CC (D.κC m jC) (D.rC m jC) P₀) :
    ∃ cl : S2 × S2 × S2 → (SA).X.OrbitSpace, ContinuousAt cl P₀ ∧
      ∀ᶠ P in 𝓝 P₀, ∃ x ∈ ZS, cl P = (SA).X.π x ∧ p1cptCP m (EVc x) = P := by
  classical
  have hFc := p1ij_continuousAt_F D.CC (D.κC m jC) h
  obtain ⟨hg, hd, m₁, hR, hrg⟩ := h
  set F := p1ijF (D.κC m jC) with hF
  have hO' := (p1cpt_C_isOpen (p1Pt (D.κC m jC) 0, p1Pt (D.κC m jC) 1)).mem_nhds hg
  have hQt := ((p1cpt_C_continuousOn (p1Pt (D.κC m jC) 0, p1Pt (D.κC m jC) 1)).2.continuousAt
    hO').tendsto
  have hHD := hQt.eventually (p := fun q => P1inxHitDom (D.κC m jC) (p1Pt (D.κC m jC) 0, q))
    (p1ij_hitDom_nhds hd)
  have hM := hFc.tendsto.eventually (p1ij_rg_open hR hσ hrg)
  set O := p1cuO D.CC isCutoff_stdCutoff (D.rC m jC) with hO
  set X : S2 × S2 × S2 → (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 :=
    fun P => p1ijX hR (F P).1 (F P).2 with hX
  have hmem : ∀ P, P1ijRg hR (D.rC m jC) (F P) → X P ∈ O := fun P e =>
    p1ijX_mem hR e.2.1 e.2.2
  have hX0 : X P₀ ∈ O := hmem _ hrg
  set cls : _ → (SA).X.OrbitSpace := fun v => if h : v ∈ O then
    (SA).X.π ⟨ULift.up (.C m jC), ULift.up ⟨v, h⟩⟩
    else (SA).X.π ⟨ULift.up (.C m jC), ULift.up ⟨_, hX0⟩⟩ with hcls
  have hcO : ContinuousOn cls O := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hup : Continuous fun v : O => (ULift.up v : (p1g2Psi D (.C m jC)).O) := by
      exact continuous_uliftUp
    have hmk : Continuous fun v : O =>
        (⟨ULift.up (.C m jC), (ULift.up v : (p1g2Psi D (.C m jC)).O)⟩ : (SA).Obj) :=
      continuous_sigmaMk.comp hup
    refine ((SA).X.continuous_π.comp hmk).congr ?_
    intro v
    change _ = cls v.1
    rw [hcls]
    dsimp only [Function.comp_apply]
    rw [dif_pos v.2]
    rfl
  have hXc : ContinuousAt X P₀ :=
    ContinuousAt.comp (g := fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => p1ijX hR p.1 p.2) (f := F)
      (p1ij_continuousAt_X_of hR hσ hrg.1 hrg.2.1) hFc
  refine ⟨fun y => cls (X y), ?_, ?_⟩
  · have h1 : Tendsto X (𝓝 P₀) (𝓝[O] (X P₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨hXc.tendsto, hM.mono fun y h => hmem y h⟩
    exact (hcO _ hX0).tendsto.comp h1
  · filter_upwards [hM, hO', hHD] with P e1 e2 e3
    have hXy := hmem P e1
    have hc : cls (X P) = (SA).X.π ⟨ULift.up (.C m jC), p1ijCPt hR m jC hXy⟩ := by
      rw [hcls]; exact dif_pos hXy
    obtain ⟨hA0, hv⟩ := p1ij_F_val (D.κC m jC) e2 e3
    obtain ⟨hz, hev⟩ := p1ij_C_zero D In h322 N hT k' δ' hσ hR m jC e1.1 hA0 hXy
    exact ⟨_, hz, hc, hev.trans hv⟩

include hσ in
/-- **`exN` near the diagonal** for a family with `P1IjNear D`. -/
theorem p1ij_exN (hW : P1IjNear D) {p : S2 × S2 × S2} (h1 : p ∉ p1Conf3) (h2 : ¬ P1cmDiag p)
    (hd : p1inuSpr p < 4 * D.εN) : ∃ x ∈ ZS, EVc x = p := by
  obtain ⟨s, hq, hk⟩ := p1cm_exists_stratum h1 h2
  rw [p1inuSpr_NP hq] at hd
  obtain ⟨m, hm⟩ := p1ij_NP_CP s
  set X := (p1cptNP s p).1 with hX
  set Y := (p1cptNP s p).2.1 with hY
  have hp : p1insNPinv s (X, Y, Y) = p :=
    p1cm_NP_injective s ((p1ins_NP_inv s _).trans (Prod.ext rfl (Prod.ext rfl hq.symm)))
  obtain ⟨j, hj⟩ := hW m X Y hd
  obtain ⟨cl, -, hcl⟩ := p1ij_univ_near D In h322 N hT k' δ' hσ m j (hj hk)
  obtain ⟨x, hx, -, hev⟩ := hcl.self_of_nhds
  exact ⟨x, hx, p1cm_CP_injective m (by rw [hev, ← hp, hm])⟩

include hσ in
/-- **`Θ_N` is continuous over `a = 0` near the diagonal** for a family with `P1IjNear D`. -/
theorem p1ij_contN (hnf : P1InpNF D In h322 N hT k' δ') (hW : P1IjNear D) (s m' : Fin 3)
    {z₀ : S2 × S2 × ℂ} (hz : P1cmNDom m' z₀) (ha : z₀.2.2 = 0)
    (hd : dist z₀.1 z₀.2.1 < 4 * D.εN) :
    ContinuousWithinAt (ThN s m') {z | P1cmNDom m' z} z₀ := by
  obtain ⟨X, Y, a⟩ := z₀
  change a = 0 at ha
  subst ha
  change dist X Y < _ at hd
  have hk : X ≠ Y := hz.1.2.1
  obtain ⟨m, hm⟩ := p1ij_NP_CP s
  obtain ⟨j, hj⟩ := hW m X Y hd
  obtain ⟨cl, hclc, hcl⟩ := p1ij_univ_near D In h322 N hT k' δ' hσ m j (hj hk)
  set P : S2 × S2 × ℂ → S2 × S2 × S2 := fun z => p1cptCP m (p1insNPinv s (p1cmNTrip m' z)) with hP
  have hP0 : P (X, Y, 0) = (X, Y, Y) := by
    simp only [hP]; rw [p1cm_NTrip_zero m' hz.1, hm]
  have hPc : ContinuousAt P (X, Y, 0) :=
    ((p1cm_continuous_CP m).comp (p1ins_continuous_NPinv s)).continuousAt.comp
      (p1ins_continuousAt_NTrip hz.1)
  have hPt : Tendsto P (𝓝 (X, Y, 0)) (𝓝 (X, Y, Y)) := by
    have h := hPc.tendsto; rwa [hP0] at h
  have hcont : ContinuousAt (fun z => cl (P z)) (X, Y, 0) :=
    ContinuousAt.comp (g := cl) (f := P) (by rw [hP0]; exact hclc) hPc
  have heq : ∀ᶠ z in 𝓝 (X, Y, (0 : ℂ)), z ∈ {z | P1cmNDom m' z} → ThN s m' z = cl (P z) := by
    filter_upwards [hPt.eventually hcl] with z ⟨x, hx, hπ, hev⟩ hzD
    rw [hπ]
    have hevX : EVc x = p1insNPinv s (p1cmNTrip m' z) := p1cm_CP_injective m hev
    obtain ⟨x', hx', hπ', hev'⟩ := p1ins_thN_spec (D := D) (In := In) (h322 := h322) (N := N)
      (hT := hT) (k' := k') (δ' := δ') (s := s) (m := m') (z := z)
      ⟨x, hx, by rw [hevX, p1ins_NP_inv]⟩
    rw [← hπ']
    have e : EVc x' = p1insNPinv s (p1cmNTrip m' z) :=
      p1cm_NP_injective s (hev'.trans (p1ins_NP_inv s _).symm)
    refine p1ins_uniq D In h322 N hT k' δ' hnf x' hx' x hx (e.trans hevX.symm) fun hdg => ?_
    apply p1ins_NTrip_not_diag hzD
    rw [← hev']
    exact (p1ins_NP_diag_iff s _).2 hdg
  exact hcont.continuousWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 heq)
    (heq.self_of_nhds hz)

include hσ in
/-- **`P1IjNodal` from `P1IjNear D`**, `P1gcSig D.CC` and `P1InpNF`. -/
theorem p1ij_nodal (hnf : P1InpNF D In h322 N hT k' δ') (hW : P1IjNear D) :
    P1IjNodal D In h322 N hT k' δ' where
  exN _ h1 h2 hd := p1ij_exN D In h322 N hT k' δ' hσ hW h1 h2 hd
  contN s m _ hz ha hd := p1ij_contN D In h322 N hT k' δ' hσ hnf hW s m hz ha hd

end Near

end GWMemoir
