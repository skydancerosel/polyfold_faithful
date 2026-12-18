import GWMemoir.P1CptFam

/-!
# Holomorphic families toward compactness: inversion on the three nodal chart types

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
Proposition 3.12 (p. 69) and §2.1 (pp. 13, 20), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  On each nodal chart
type a holomorphic object has a Möbius main map `G = M_{(s, s', q)}`, pinned at the two points
`e₀, e₁` of the main sphere (`χ = 1, i`) by two values `s, s'` (the stabilization constraints;
for `N_s` the value at the marked point `z_k = e₀` is one of them), and with the value `q` at the
node `e₂` (`χ = 0`).  In the glued coordinate `z = χ` of the main sphere a ghost point at
`w` sits at `z = c(a)/w` (`p1tco_Phi_ghost`).  Below, for values near each chart type, the
gluing parameters and `q` are found, are unique, and depend continuously on the values.  We
write `c(a) = nodeDef212_cc a` (`= nodeSa_c a` for `a ≠ 0`, `= 0` at `a = 0`), with continuous
inverse `nodeDef212_ccInv` on `|w| < r₀` (`nodeDef212_ccH`).

* **`p1cpt_N_invert`** (chart `N_s` at a ghost bubble with two marked points, the ghost points at
  `w = 1, i`, so `z = c(a), -i c(a)`): for `p = (p_k, p_i, p_j)` in `P1cptNGood s₀` there are
  `a = p1cptNA s₀ p` and `q = p1cptNQ s₀ p` with `G = M_{(p_k, s₀, q)}`, `G(χ⁻¹ c(a)) = p_i`,
  `G(χ⁻¹(-i c(a))) = p_j`; `a = 0` iff `p_i = p_j` (then `q = p_i`); unique among `|a'| < 1/2`.
  `p1cpt_N_continuousOn_A`, `p1cpt_N_continuousOn_Q`, `p1cpt_N_isOpen`; **`p1cpt_N_nhds`**: for a
  centre `(k₀, s₀, q₀) ∈ Conf₃` and every radius `r > 0`, the configurations with `|a| < r`
  form an open neighbourhood of `(k₀, q₀, q₀)`; `p1cpt_N_roundtrip`, `p1cpt_N_witness`.
* **`p1cpt_T_invert`** (chart `T_λ` at `D₁₂₃`, ghost points `χ⁻¹ λ, -e₂, χ⁻¹(λκ)` at
  `z = c/λ, 0, c/(λκ)`): for distinct values with `p₁` the value at `-e₂`, `q = p₁`, and
  `a = p1cptTA`, `κ = p1cptTK` are explicit (`c(a) = λ χ(G⁻¹ p₀)`, `κ = χ(G⁻¹ p₀)/χ(G⁻¹ p₂)`),
  unique among `a' ≠ 0`, continuous (`p1cpt_T_continuousOn`); `p1cpt_T_roundtrip`.  At `a = 0`
  the three values coincide for every `κ`, so `κ` is not a function of the values there.
* **`p1cpt_C_invert`** (corner chart, chain `A – B – C`, `z_k` on `B`, `z_i, z_j` on `C`, at
  `χ_A = c₁, c₁c₂, -i c₁c₂`): the pair solver gives `w = c₁c₂` and `q`, then
  `c₁ = χ(G⁻¹ p_k)`, `c₂ = w/c₁`; unique among `a₁' ≠ 0`, continuous
  (`p1cpt_C_continuousOn`); `a₂ = 0` iff `p_i = p_j`; `p1cpt_C_roundtrip`.  At `a₁ = 0` the
  three values coincide.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Topology

noncomputable section

namespace GWMemoir

/-! ## 1. The gluing coordinate and its inverse -/

lemma p1cpt_r0_le : nodeDef212_r0 ≤ 1 / 4 := nodeDef212_r0_lt.le

lemma p1cpt_ccInv_zero : nodeDef212_ccInv 0 = 0 := by
  have := nodeDef212_ccInv_cc (a := 0); rwa [nodeDef212_cc_zero] at this

lemma p1cpt_ccInv_eq_zero_iff {w : ℂ} (hw : ‖w‖ < nodeDef212_r0) :
    nodeDef212_ccInv w = 0 ↔ w = 0 := by
  constructor
  · intro h; rw [← nodeDef212_cc_ccInv hw, h, nodeDef212_cc_zero]
  · rintro rfl; exact p1cpt_ccInv_zero

lemma p1cpt_continuousOn_ccInv : ContinuousOn nodeDef212_ccInv (Metric.ball 0 nodeDef212_r0) :=
  nodeDef212_ccH.continuousOn_symm

lemma p1cpt_continuousAt_ccInv {w : ℂ} (hw : ‖w‖ < nodeDef212_r0) :
    ContinuousAt nodeDef212_ccInv w :=
  p1cpt_continuousOn_ccInv.continuousAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))

lemma p1cpt_norm_cc_lt {a : ℂ} (ha : ‖a‖ < 1 / 2) : ‖nodeDef212_cc a‖ < 1 / 4 :=
  (nodeDef212_norm_cc_lt ha).trans nodeDef212_r0_lt

lemma p1cpt_mob_eq {x : S2 × S2 × S2} (hx : x ∈ p1Conf3) (y : S2) :
    p1cfMob x (p1cfMobInv x y) = y := by
  rw [p1cfMob_of hx, p1cfMobInv_of hx, p1Mob_p1MobInv]

lemma p1cpt_mobInv_eq {x : S2 × S2 × S2} (hx : x ∈ p1Conf3) (y : S2) :
    p1cfMobInv x (p1cfMob x y) = y := by
  rw [p1cfMob_of hx, p1cfMobInv_of hx, p1MobInv_p1Mob]

lemma p1cpt_mob_pt (x : S2 × S2 × S2) (hx : x ∈ p1Conf3) :
    p1cfMob x (pt 0) = x.1 ∧ p1cfMob x (pt 1) = x.2.1 ∧ p1cfMob x (pt 2) = x.2.2 := by
  rw [p1cfMob_of hx, p1cfMob_of hx, p1cfMob_of hx]
  exact ⟨p1Mob_eval ⟨x, hx⟩ 0, p1Mob_eval ⟨x, hx⟩ 1, p1Mob_eval ⟨x, hx⟩ 2⟩

lemma p1cpt_mob_injective {x : S2 × S2 × S2} (hx : x ∈ p1Conf3) : Injective (p1cfMob x) :=
  fun y y' h => by rw [← p1cpt_mobInv_eq hx y, h, p1cpt_mobInv_eq hx]

/-- `χ(M_x⁻¹ y)` is a nonzero complex number when `y ≠ x₂` and `y ≠ M_x(-e₂)`. -/
lemma p1cpt_chi_ne_zero {x : S2 × S2 × S2} (hx : x ∈ p1Conf3) {y : S2} (h2 : y ≠ x.2.2)
    (hn : y ≠ p1cfMob x (-pt 2)) : nodeU_chart (p1cfMobInv x y) ≠ 0 := by
  have hne : p1cfMobInv x y ≠ -pt 2 := fun e => hn (by rw [← e, p1cpt_mob_eq hx])
  rw [Ne, nodeSa_chi_eq_zero_iff hne]
  intro e; apply h2; rw [← p1cpt_mob_eq hx y, e, (p1cpt_mob_pt x hx).2.2]

lemma p1cpt_mob_chi {x : S2 × S2 × S2} (hx : x ∈ p1Conf3) {y : S2}
    (hn : y ≠ p1cfMob x (-pt 2)) :
    p1cfMob x (nodeU_chart.symm (nodeU_chart (p1cfMobInv x y))) = y := by
  have hne : p1cfMobInv x y ≠ -pt 2 := fun e => hn (by rw [← e, p1cpt_mob_eq hx])
  rw [nodeSa_chi_symm_chi hne, p1cpt_mob_eq hx]

lemma p1cpt_chi_of_mob {x : S2 × S2 × S2} (hx : x ∈ p1Conf3) {y : S2} {z : ℂ}
    (h : p1cfMob x (nodeU_chart.symm z) = y) : nodeU_chart (p1cfMobInv x y) = z := by
  rw [← h, p1cpt_mobInv_eq hx, nodeSa_chi_chi_symm]

lemma p1cpt_eventually_ne {X : Type*} [TopologicalSpace X] {f g : X → S2} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : f x ≠ g x) : ∀ᶠ y in 𝓝 x, f y ≠ g y :=
  (hf.prodMk hg).preimage_mem_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h)

lemma p1cpt_continuousAt_chiInv {x : S2 × S2 × S2} (hx : x ∈ p1Conf3) {y : S2}
    (hn : y ≠ p1cfMob x (-pt 2)) :
    ContinuousAt (fun q : (S2 × S2 × S2) × S2 => nodeU_chart (p1cfMobInv q.1 q.2)) (x, y) := by
  have hne : p1cfMobInv x y ≠ -pt 2 := fun e => hn (by rw [← e, p1cpt_mob_eq hx])
  exact ContinuousAt.comp (g := nodeU_chart)
    (f := fun q : (S2 × S2 × S2) × S2 => p1cfMobInv q.1 q.2)
    (p1cf_continuousAt_chi hne) (p1cf_continuousAt_mobInv hx y)

/-! ## 2. The ghost-bubble charts `N_s` -/

section N

variable (s₀ : S2)

/-- The data `(x, y) = ((p_k, s₀, p_i), p_j)` of the pair solver. -/
def p1cptNx (p : S2 × S2 × S2) : S2 × S2 × S2 := (p.1, s₀, p.2.1)

/-- **The gluing parameter** `a = c⁻¹(c)` of `N_s`. -/
def p1cptNA (p : S2 × S2 × S2) : ℂ := nodeDef212_ccInv (p1cfC (p1cptNx s₀ p) p.2.2)

/-- **The value at the node** `q = G(e₂)` of `N_s`. -/
def p1cptNQ (p : S2 × S2 × S2) : S2 := p1cfQ (p1cptNx s₀ p) p.2.2

/-- **The domain of the inversion on `N_s`**: `p_k, s₀, p_i` distinct, `p_j ≠ s₀`, `|K| < r₀`. -/
def P1cptNGood (p : S2 × S2 × S2) : Prop := p1cfGood nodeDef212_r0 (p1cptNx s₀ p) p.2.2

variable {s₀}

/-- **Inversion on `N_s`** (`p1cpt_N_invert`): on `P1cptNGood s₀`, with `a = p1cptNA s₀ p`,
`q = p1cptNQ s₀ p`, `G = M_{(p_k, s₀, q)}`: `|a| < 1/2`, `G(e₀) = p_k`, `G(e₁) = s₀`,
`G(χ⁻¹ c(a)) = p_i`, `G(χ⁻¹(-i c(a))) = p_j`, `a = 0` iff `p_i = p_j`, and every `(a', q')` with
`|a'| < 1/2` and the same conditions is `(a, q)`. -/
theorem p1cpt_N_invert {p : S2 × S2 × S2} (hp : P1cptNGood s₀ p) :
    ‖p1cptNA s₀ p‖ < 1 / 2 ∧ (p.1, s₀, p1cptNQ s₀ p) ∈ p1Conf3 ∧
      p1cfMob (p.1, s₀, p1cptNQ s₀ p) (pt 0) = p.1 ∧
      p1cfMob (p.1, s₀, p1cptNQ s₀ p) (pt 1) = s₀ ∧
      p1cfMob (p.1, s₀, p1cptNQ s₀ p) (nodeU_chart.symm (nodeDef212_cc (p1cptNA s₀ p))) = p.2.1 ∧
      p1cfMob (p.1, s₀, p1cptNQ s₀ p)
          (nodeU_chart.symm (-Complex.I * nodeDef212_cc (p1cptNA s₀ p))) = p.2.2 ∧
      (p1cptNA s₀ p = 0 ↔ p.2.2 = p.2.1) ∧
      ∀ (a' : ℂ) (q' : S2), ‖a'‖ < 1 / 2 → (p.1, s₀, q') ∈ p1Conf3 →
        p1cfMob (p.1, s₀, q') (nodeU_chart.symm (nodeDef212_cc a')) = p.2.1 →
        p1cfMob (p.1, s₀, q') (nodeU_chart.symm (-Complex.I * nodeDef212_cc a')) = p.2.2 →
        a' = p1cptNA s₀ p ∧ q' = p1cptNQ s₀ p := by
  obtain ⟨hC, hQ, h1, h2, h0⟩ := p1cf_pair_spec p1cpt_r0_le hp
  have hcc : nodeDef212_cc (p1cptNA s₀ p) = p1cfC (p1cptNx s₀ p) p.2.2 :=
    nodeDef212_cc_ccInv hC
  obtain ⟨e0, e1, -⟩ := p1cpt_mob_pt _ hQ
  refine ⟨nodeDef212_norm_ccInv_lt hC, hQ, e0, e1, ?_, ?_, ?_, ?_⟩
  · rw [hcc]; exact h1
  · rw [hcc]; exact h2
  · rw [p1cptNA, p1cpt_ccInv_eq_zero_iff hC]; exact h0
  · intro a' q' ha' hQ' k1 k2
    obtain ⟨u1, u2⟩ := p1cf_pair_unique hp (p1cpt_norm_cc_lt ha') hQ' k1 k2
    refine ⟨?_, u2⟩
    rw [p1cptNA, ← u1, nodeDef212_ccInv_cc]

/-- **The domain `P1cptNGood s₀` is open.** -/
theorem p1cpt_N_isOpen (s₀ : S2) : IsOpen {p : S2 × S2 × S2 | P1cptNGood s₀ p} := by
  have hc : Continuous fun p : S2 × S2 × S2 => ((p1cptNx s₀ p, p.2.2) : (S2 × S2 × S2) × S2) :=
    (continuous_fst.prodMk (continuous_const.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  exact (p1cf_isOpen_good nodeDef212_r0).preimage hc

lemma p1cpt_N_continuous_x (s₀ : S2) :
    Continuous fun p : S2 × S2 × S2 => ((p1cptNx s₀ p, p.2.2) : (S2 × S2 × S2) × S2) :=
  (continuous_fst.prodMk (continuous_const.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

/-- **The gluing parameter of `N_s` depends continuously on the values.** -/
theorem p1cpt_N_continuousOn_A (s₀ : S2) :
    ContinuousOn (p1cptNA s₀) {p | P1cptNGood s₀ p} := by
  intro p hp
  have hC := (p1cf_pair_spec p1cpt_r0_le hp).1
  have h1 : ContinuousAt (fun p : S2 × S2 × S2 => p1cfC (p1cptNx s₀ p) p.2.2) p :=
    ContinuousAt.comp (g := fun q : (S2 × S2 × S2) × S2 => p1cfC q.1 q.2)
      (f := fun p : S2 × S2 × S2 => ((p1cptNx s₀ p, p.2.2) : (S2 × S2 × S2) × S2))
      (p1cf_continuousAt_C p1cpt_r0_le hp) (p1cpt_N_continuous_x s₀).continuousAt
  have h2 : ContinuousAt
      (fun p : S2 × S2 × S2 => nodeDef212_ccInv (p1cfC (p1cptNx s₀ p) p.2.2)) p :=
    ContinuousAt.comp (g := nodeDef212_ccInv)
      (f := fun p : S2 × S2 × S2 => p1cfC (p1cptNx s₀ p) p.2.2) (p1cpt_continuousAt_ccInv hC) h1
  exact h2.continuousWithinAt

/-- **The value at the node of `N_s` depends continuously on the values.** -/
theorem p1cpt_N_continuousOn_Q (s₀ : S2) :
    ContinuousOn (p1cptNQ s₀) {p | P1cptNGood s₀ p} :=
  (p1cf_continuousOn_Q p1cpt_r0_le).comp (p1cpt_N_continuous_x s₀).continuousOn fun _ hp => hp

/-- At the centre `(k₀, q₀, q₀)` of `N_s` (`(k₀, s₀, q₀) ∈ Conf₃`) the domain contains the
configuration, with `a = 0` and `q = q₀`. -/
theorem p1cpt_N_centre {k₀ q₀ : S2} (h : (k₀, s₀, q₀) ∈ p1Conf3) :
    P1cptNGood s₀ (k₀, q₀, q₀) ∧ p1cptNA s₀ (k₀, q₀, q₀) = 0 := by
  have hT : p1cfT (k₀, s₀, q₀) q₀ = pt 2 := (p1cfT_eq_pt2_iff h).2 rfl
  have hK : p1cfK (k₀, s₀, q₀) q₀ = 0 := by rw [p1cfK, hT, p1cf_chi_pt2]
  refine ⟨⟨h, h.2.2.symm, ?_⟩, ?_⟩
  · change ‖p1cfK (k₀, s₀, q₀) q₀‖ < nodeDef212_r0
    rw [hK, norm_zero]; exact nodeDef212_r0_pos
  · change nodeDef212_ccInv (p1cfKInv (p1cfK (k₀, s₀, q₀) q₀)) = 0
    rw [hK, p1cf_kInv_zero, p1cpt_ccInv_zero]

/-- **Radii** (`p1cpt_N_nhds`): for a centre `(k₀, s₀, q₀) ∈ Conf₃` and `r > 0`, the
configurations in `P1cptNGood s₀` with `|a| < r` form an open neighbourhood of `(k₀, q₀, q₀)`. -/
theorem p1cpt_N_nhds {k₀ q₀ : S2} (h : (k₀, s₀, q₀) ∈ p1Conf3) {r : ℝ} (hr : 0 < r) :
    IsOpen {p : S2 × S2 × S2 | P1cptNGood s₀ p ∧ ‖p1cptNA s₀ p‖ < r} ∧
      (k₀, q₀, q₀) ∈ {p : S2 × S2 × S2 | P1cptNGood s₀ p ∧ ‖p1cptNA s₀ p‖ < r} := by
  have hO := (p1cpt_N_continuousOn_A s₀).isOpen_inter_preimage (p1cpt_N_isOpen s₀)
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := r))
  obtain ⟨hg, ha⟩ := p1cpt_N_centre h
  refine ⟨?_, hg, by rw [ha, norm_zero]; exact hr⟩
  convert hO using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_ball_zero_iff]

/-- **Round trip on `N_s`**: for `Q = (k, s₀, q) ∈ Conf₃` and `|a| < 1/2` with `|κ(c(a))| < r₀`,
the values `(k, M_Q(χ⁻¹ c(a)), M_Q(χ⁻¹(-i c(a))))` lie in `P1cptNGood s₀` and give back
`(a, q)`. -/
theorem p1cpt_N_roundtrip (Q : p1Conf3) {a : ℂ} (ha : ‖a‖ < 1 / 2)
    (hk : ‖nodeSa_kappa (nodeDef212_cc a)‖ < nodeDef212_r0) :
    P1cptNGood Q.1.2.1 (Q.1.1, p1Mob Q (nodeU_chart.symm (nodeDef212_cc a)),
        p1Mob Q (nodeU_chart.symm (-Complex.I * nodeDef212_cc a))) ∧
      p1cptNA Q.1.2.1 (Q.1.1, p1Mob Q (nodeU_chart.symm (nodeDef212_cc a)),
        p1Mob Q (nodeU_chart.symm (-Complex.I * nodeDef212_cc a))) = a ∧
      p1cptNQ Q.1.2.1 (Q.1.1, p1Mob Q (nodeU_chart.symm (nodeDef212_cc a)),
        p1Mob Q (nodeU_chart.symm (-Complex.I * nodeDef212_cc a))) = Q.1.2.2 := by
  obtain ⟨hg, hC, hQ⟩ := p1cf_good_roundtrip Q (p1cpt_norm_cc_lt ha) hk
  refine ⟨hg, ?_, hQ⟩
  show nodeDef212_ccInv (p1cfC (Q.1.1, Q.1.2.1, p1Mob Q (nodeU_chart.symm (nodeDef212_cc a)))
    (p1Mob Q (nodeU_chart.symm (-Complex.I * nodeDef212_cc a)))) = a
  rw [hC, nodeDef212_ccInv_cc]

/-- `|κ(c)| < r₀` for `|c| ≤ r₀/8`. -/
lemma p1cpt_kappa_small {c : ℂ} (hc : ‖c‖ ≤ nodeDef212_r0 / 8) :
    ‖nodeSa_kappa c‖ < nodeDef212_r0 := by
  have hr := nodeDef212_r0_pos
  have hr' := nodeDef212_r0_lt
  have h := p1cf_norm_kappa_le (c := c) (by linarith)
  nlinarith

/-- **Witness**: at the centre `p1Std` and `a = c⁻¹(r₀/8) ≠ 0`, the round trip applies. -/
theorem p1cpt_N_witness :
    ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < 1 / 2 ∧
      P1cptNGood (pt 1) (pt 0, p1Mob p1Std (nodeU_chart.symm (nodeDef212_cc a)),
        p1Mob p1Std (nodeU_chart.symm (-Complex.I * nodeDef212_cc a))) ∧
      p1cptNA (pt 1) (pt 0, p1Mob p1Std (nodeU_chart.symm (nodeDef212_cc a)),
        p1Mob p1Std (nodeU_chart.symm (-Complex.I * nodeDef212_cc a))) = a := by
  have hr := nodeDef212_r0_pos
  set w : ℂ := ((nodeDef212_r0 / 8 : ℝ) : ℂ)
  have hw : ‖w‖ = nodeDef212_r0 / 8 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; linarith
  have hwr : ‖w‖ < nodeDef212_r0 := by rw [hw]; linarith
  set a := nodeDef212_ccInv w
  have hca : nodeDef212_cc a = w := nodeDef212_cc_ccInv hwr
  have ha : ‖a‖ < 1 / 2 := nodeDef212_norm_ccInv_lt hwr
  have hk : ‖nodeSa_kappa (nodeDef212_cc a)‖ < nodeDef212_r0 := by
    rw [hca]; exact p1cpt_kappa_small hw.le
  obtain ⟨hg, hA, -⟩ := p1cpt_N_roundtrip p1Std ha hk
  refine ⟨a, fun h => hw0 (by rw [← hca, h, nodeDef212_cc_zero]), ha, hg, hA⟩

end N

/-! ## 3. The charts `T_λ` at `D₁₂₃` -/

section T

variable (s : S2 × S2) (l : ℂ)

/-- The main triple `(s, s', p₁)`: the values at `e₀, e₁` and at the node. -/
def p1cptTx (p : S2 × S2 × S2) : S2 × S2 × S2 := (s.1, s.2, p.2.1)

/-- `u = χ(G⁻¹ y)`, the glued coordinate of the point with value `y`. -/
def p1cptTu (p : S2 × S2 × S2) (y : S2) : ℂ := nodeU_chart (p1cfMobInv (p1cptTx s p) y)

/-- **The gluing constant** `c = λ χ(G⁻¹ p₀)`. -/
def p1cptTc (p : S2 × S2 × S2) : ℂ := l * p1cptTu s p p.1

/-- **The gluing parameter** `a = c⁻¹(λ χ(G⁻¹ p₀))`. -/
def p1cptTA (p : S2 × S2 × S2) : ℂ := nodeDef212_ccInv (p1cptTc s l p)

/-- **The ghost cross-ratio** `κ = χ(G⁻¹ p₀)/χ(G⁻¹ p₂)`. -/
def p1cptTK (p : S2 × S2 × S2) : ℂ := p1cptTu s p p.1 / p1cptTu s p p.2.2

/-- **The domain of the inversion on `T_λ`**: `s, s', p₁` distinct, `p₀, p₂ ∉ {p₁, G(-e₂)}`,
`|λ χ(G⁻¹ p₀)| < r₀`. -/
def P1cptTGood (p : S2 × S2 × S2) : Prop :=
  p1cptTx s p ∈ p1Conf3 ∧ p.1 ≠ p.2.1 ∧ p.2.2 ≠ p.2.1 ∧ p.1 ≠ p1cfMob (p1cptTx s p) (-pt 2) ∧
    p.2.2 ≠ p1cfMob (p1cptTx s p) (-pt 2) ∧ ‖p1cptTc s l p‖ < nodeDef212_r0

variable {s l}

/-- **Inversion on `T_λ`** (`p1cpt_T_invert`): on `P1cptTGood s λ`, `λ ≠ 0`, with
`a = p1cptTA`, `κ = p1cptTK` and `G = M_{(s, s', p₁)}`: `a ≠ 0`, `|a| < 1/2`, `κ ≠ 0`, `κ = 1`
iff `p₀ = p₂`, `G(χ⁻¹(c(a)/λ)) = p₀`, `G(e₂) = p₁`, `G(χ⁻¹(c(a)/(λκ))) = p₂`; every
`(a', κ', q')` with `a' ≠ 0`, `κ' ≠ 0` and the same conditions is `(a, κ, p₁)`. -/
theorem p1cpt_T_invert (hl : l ≠ 0) {p : S2 × S2 × S2} (hp : P1cptTGood s l p) :
    p1cptTA s l p ≠ 0 ∧ ‖p1cptTA s l p‖ < 1 / 2 ∧ p1cptTK s p ≠ 0 ∧
      (p1cptTK s p = 1 ↔ p.1 = p.2.2) ∧
      p1cfMob (s.1, s.2, p.2.1) (nodeU_chart.symm (nodeSa_c (p1cptTA s l p) / l)) = p.1 ∧
      p1cfMob (s.1, s.2, p.2.1) (pt 2) = p.2.1 ∧
      p1cfMob (s.1, s.2, p.2.1)
          (nodeU_chart.symm (nodeSa_c (p1cptTA s l p) / (l * p1cptTK s p))) = p.2.2 ∧
      ∀ (a' κ' : ℂ) (q' : S2), a' ≠ 0 → κ' ≠ 0 → (s.1, s.2, q') ∈ p1Conf3 →
        p1cfMob (s.1, s.2, q') (nodeU_chart.symm (nodeSa_c a' / l)) = p.1 →
        p1cfMob (s.1, s.2, q') (pt 2) = p.2.1 →
        p1cfMob (s.1, s.2, q') (nodeU_chart.symm (nodeSa_c a' / (l * κ'))) = p.2.2 →
        a' = p1cptTA s l p ∧ κ' = p1cptTK s p ∧ q' = p.2.1 := by
  obtain ⟨hx, h10, h21, h1n, h2n, hc⟩ := hp
  have ua := p1cpt_chi_ne_zero hx h10 h1n
  have ub := p1cpt_chi_ne_zero hx h21 h2n
  change p1cptTu s p p.1 ≠ 0 at ua
  change p1cptTu s p p.2.2 ≠ 0 at ub
  have hc0 : p1cptTc s l p ≠ 0 := mul_ne_zero hl ua
  have hcc : nodeDef212_cc (p1cptTA s l p) = p1cptTc s l p := nodeDef212_cc_ccInv hc
  have hA0 : p1cptTA s l p ≠ 0 := fun h => hc0 (by rw [← hcc, h, nodeDef212_cc_zero])
  have hcA : nodeSa_c (p1cptTA s l p) = l * p1cptTu s p p.1 := by
    rw [← nodeDef212_cc_of_ne hA0, hcc]; rfl
  have hK0 : p1cptTK s p ≠ 0 := div_ne_zero ua ub
  have hpt := p1cpt_mob_pt _ hx
  refine ⟨hA0, nodeDef212_norm_ccInv_lt hc, hK0, ?_, ?_, hpt.2.2, ?_, ?_⟩
  · rw [p1cptTK, div_eq_one_iff_eq ub]
    constructor
    · intro e
      rw [← p1cpt_mob_chi hx h1n, ← p1cpt_mob_chi hx h2n]
      exact congrArg _ (congrArg _ e)
    · intro e; rw [p1cptTu, p1cptTu, e]
  · rw [hcA, mul_div_cancel_left₀ _ hl]; exact p1cpt_mob_chi hx h1n
  · have e : l * p1cptTu s p p.1 / (l * p1cptTK s p) = p1cptTu s p p.2.2 := by
      rw [p1cptTK]; field_simp
    rw [hcA, e]; exact p1cpt_mob_chi hx h2n
  · intro a' κ' q' ha0 hκ0 hQ' k1 k2 k3
    have hq : q' = p.2.1 := by rw [← k2, (p1cpt_mob_pt _ hQ').2.2]
    subst hq
    have v1 := p1cpt_chi_of_mob hx k1
    have v3 := p1cpt_chi_of_mob hx k3
    change p1cptTu s p p.1 = nodeSa_c a' / l at v1
    change p1cptTu s p p.2.2 = nodeSa_c a' / (l * κ') at v3
    have hc' := nodeSa_c_ne_zero a'
    refine ⟨?_, ?_, rfl⟩
    · rw [p1cptTA, p1cptTc, v1, mul_div_cancel₀ _ hl, ← nodeDef212_cc_of_ne ha0,
        nodeDef212_ccInv_cc]
    · rw [p1cptTK, v1, v3]; field_simp

lemma p1cpt_T_continuous_x (s : S2 × S2) :
    Continuous fun p : S2 × S2 × S2 => p1cptTx s p :=
  continuous_const.prodMk (continuous_const.prodMk (continuous_fst.comp continuous_snd))

lemma p1cpt_T_continuousAt_u {p : S2 × S2 × S2} (hx : p1cptTx s p ∈ p1Conf3) {f : S2 × S2 × S2 → S2}
    (hf : Continuous f) (hn : f p ≠ p1cfMob (p1cptTx s p) (-pt 2)) :
    ContinuousAt (fun p' => p1cptTu s p' (f p')) p :=
  ContinuousAt.comp (g := fun q : (S2 × S2 × S2) × S2 => nodeU_chart (p1cfMobInv q.1 q.2))
    (f := fun p' => ((p1cptTx s p', f p') : (S2 × S2 × S2) × S2))
    (p1cpt_continuousAt_chiInv hx hn) ((p1cpt_T_continuous_x s).prodMk hf).continuousAt

/-- **The domain `P1cptTGood s λ` is open.** -/
theorem p1cpt_T_isOpen (s : S2 × S2) (l : ℂ) : IsOpen {p : S2 × S2 × S2 | P1cptTGood s l p} := by
  have hx : IsOpen {p : S2 × S2 × S2 | p1cptTx s p ∈ p1Conf3} :=
    p1Conf3.isOpen.preimage (p1cpt_T_continuous_x s)
  have hn : ∀ f : S2 × S2 × S2 → S2, Continuous f →
      IsOpen {p : S2 × S2 × S2 | p1cptTx s p ∈ p1Conf3 ∧ f p ≠ p1cfMob (p1cptTx s p) (-pt 2)} := by
    intro f hf
    refine isOpen_iff_forall_mem_open.2 fun p hp => ?_
    have hcont : ContinuousAt (fun p' => p1cfMob (p1cptTx s p') (-pt 2)) p :=
      ContinuousAt.comp (g := fun q : (S2 × S2 × S2) × S2 => p1cfMob q.1 q.2)
        (f := fun p' => ((p1cptTx s p', -pt 2) : (S2 × S2 × S2) × S2))
        (p1cf_continuousAt_mob hp.1 _)
        ((p1cpt_T_continuous_x s).prodMk continuous_const).continuousAt
    have hev : ∀ᶠ p' in 𝓝 p, f p' ≠ p1cfMob (p1cptTx s p') (-pt 2) :=
      p1cpt_eventually_ne hf.continuousAt hcont hp.2
    obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 (Filter.inter_mem (hx.mem_nhds hp.1) hev)
    exact ⟨U, fun p' hp' => hU hp', hUo, hpU⟩
  have hA := (hn _ continuous_fst).inter (hn _ (continuous_snd.comp continuous_snd))
  have hB : IsOpen ({p : S2 × S2 × S2 | p.1 ≠ p.2.1} ∩ {p | p.2.2 ≠ p.2.1}) :=
    (isOpen_ne_fun continuous_fst (continuous_fst.comp continuous_snd)).inter
      (isOpen_ne_fun (continuous_snd.comp continuous_snd) (continuous_fst.comp continuous_snd))
  have hcont : ContinuousOn (p1cptTc s l)
      ({p : S2 × S2 × S2 | p1cptTx s p ∈ p1Conf3 ∧ p.1 ≠ p1cfMob (p1cptTx s p) (-pt 2)} ∩
        {p | p1cptTx s p ∈ p1Conf3 ∧ p.2.2 ≠ p1cfMob (p1cptTx s p) (-pt 2)}) := fun p hp =>
    (continuousAt_const.mul
      (p1cpt_T_continuousAt_u hp.1.1 continuous_fst hp.1.2)).continuousWithinAt
  have hC := hcont.isOpen_inter_preimage hA (Metric.isOpen_ball (x := (0 : ℂ)) (ε := nodeDef212_r0))
  convert hC.inter hB using 1
  ext p
  simp only [P1cptTGood, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_ball_zero_iff]
  tauto

/-- **`a` and `κ` depend continuously on the values** on `P1cptTGood s λ`. -/
theorem p1cpt_T_continuousOn (s : S2 × S2) (l : ℂ) :
    ContinuousOn (p1cptTA s l) {p | P1cptTGood s l p} ∧
      ContinuousOn (p1cptTK s) {p | P1cptTGood s l p} := by
  constructor
  · intro p hp
    have hc : ContinuousAt (p1cptTc s l) p :=
      continuousAt_const.mul (p1cpt_T_continuousAt_u hp.1 continuous_fst hp.2.2.2.1)
    exact (ContinuousAt.comp (g := nodeDef212_ccInv) (p1cpt_continuousAt_ccInv hp.2.2.2.2.2)
      hc).continuousWithinAt
  · intro p hp
    have ub := p1cpt_chi_ne_zero hp.1 hp.2.2.1 hp.2.2.2.2.1
    exact ((p1cpt_T_continuousAt_u hp.1 continuous_fst hp.2.2.2.1).div
      (p1cpt_T_continuousAt_u hp.1 (continuous_snd.comp continuous_snd) hp.2.2.2.2.1)
      ub).continuousWithinAt

/-- **Round trip on `T_λ`**: for `Q = (s, s', q) ∈ Conf₃`, `λ ≠ 0`, `a ≠ 0` with `|a| < 1/2` and
`κ ≠ 0`, the values `(M_Q(χ⁻¹(c(a)/λ)), q, M_Q(χ⁻¹(c(a)/(λκ))))` lie in `P1cptTGood` and give
back `(a, κ)`. -/
theorem p1cpt_T_roundtrip {Q : p1Conf3} (hl : l ≠ 0) {a κ : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (hκ : κ ≠ 0) :
    P1cptTGood (Q.1.1, Q.1.2.1) l (p1Mob Q (nodeU_chart.symm (nodeSa_c a / l)), Q.1.2.2,
        p1Mob Q (nodeU_chart.symm (nodeSa_c a / (l * κ)))) ∧
      p1cptTA (Q.1.1, Q.1.2.1) l (p1Mob Q (nodeU_chart.symm (nodeSa_c a / l)), Q.1.2.2,
        p1Mob Q (nodeU_chart.symm (nodeSa_c a / (l * κ)))) = a ∧
      p1cptTK (Q.1.1, Q.1.2.1) (p1Mob Q (nodeU_chart.symm (nodeSa_c a / l)), Q.1.2.2,
        p1Mob Q (nodeU_chart.symm (nodeSa_c a / (l * κ)))) = κ := by
  set p : S2 × S2 × S2 := (p1Mob Q (nodeU_chart.symm (nodeSa_c a / l)), Q.1.2.2,
        p1Mob Q (nodeU_chart.symm (nodeSa_c a / (l * κ))))
  have hxQ : p1cptTx (Q.1.1, Q.1.2.1) p = Q.1 := rfl
  have hx : p1cptTx (Q.1.1, Q.1.2.1) p ∈ p1Conf3 := by rw [hxQ]; exact Q.2
  have hM : ∀ w, p1cfMob (p1cptTx (Q.1.1, Q.1.2.1) p) w = p1Mob Q w := fun w => by
    rw [p1cfMob_of hx]; rfl
  have hc0 := nodeSa_c_ne_zero a
  have hd1 : nodeSa_c a / l ≠ 0 := div_ne_zero hc0 hl
  have hd2 : nodeSa_c a / (l * κ) ≠ 0 := div_ne_zero hc0 (mul_ne_zero hl hκ)
  have hinj := p1Mob_injective Q
  have e2 : p1Mob Q (pt 2) = Q.1.2.2 := p1Mob_eval Q 2
  have hne2 : ∀ {z : ℂ}, z ≠ 0 → p1Mob Q (nodeU_chart.symm z) ≠ Q.1.2.2 := fun hz e =>
    sdlJ_chi_symm_ne_pt2 hz (hinj (e.trans e2.symm))
  have hneN : ∀ z : ℂ,
      p1Mob Q (nodeU_chart.symm z) ≠ p1cfMob (p1cptTx (Q.1.1, Q.1.2.1) p) (-pt 2) :=
    fun z e => nodeSa_chi_symm_ne z (hinj (by rw [e, hM]))
  have u1 : p1cptTu (Q.1.1, Q.1.2.1) p p.1 = nodeSa_c a / l :=
    p1cpt_chi_of_mob hx (by rw [hM])
  have u2 : p1cptTu (Q.1.1, Q.1.2.1) p p.2.2 = nodeSa_c a / (l * κ) :=
    p1cpt_chi_of_mob hx (by rw [hM])
  have hcT : p1cptTc (Q.1.1, Q.1.2.1) l p = nodeDef212_cc a := by
    rw [p1cptTc, u1, mul_div_cancel₀ _ hl, nodeDef212_cc_of_ne ha0]
  refine ⟨⟨hx, hne2 hd1, hne2 hd2, hneN _, hneN _, ?_⟩, ?_, ?_⟩
  · rw [hcT]; exact nodeDef212_norm_cc_lt ha
  · rw [p1cptTA, hcT, nodeDef212_ccInv_cc]
  · rw [p1cptTK, u1, u2]; field_simp

end T

/-! ## 4. The corner charts -/

section C

variable (s : S2 × S2)

/-- The data `((s, s', p_i), p_j)` of the pair solver for the two points on the far ghost. -/
def p1cptCx (p : S2 × S2 × S2) : S2 × S2 × S2 := (s.1, s.2, p.2.1)

/-- `w = c₁ c₂`, the glued coordinate of `z_i` in `χ_A`. -/
def p1cptCw (p : S2 × S2 × S2) : ℂ := p1cfC (p1cptCx s p) p.2.2

/-- **The value at the node `A ∼ B`**, `q = G(e₂)`. -/
def p1cptCQ (p : S2 × S2 × S2) : S2 := p1cfQ (p1cptCx s p) p.2.2

/-- The main triple `(s, s', q)`. -/
def p1cptCm (p : S2 × S2 × S2) : S2 × S2 × S2 := (s.1, s.2, p1cptCQ s p)

/-- **`c₁ = χ(G⁻¹ p_k)`.** -/
def p1cptC1 (p : S2 × S2 × S2) : ℂ := nodeU_chart (p1cfMobInv (p1cptCm s p) p.1)

/-- **The gluing parameters** `a₁ = c⁻¹(c₁)`, `a₂ = c⁻¹(w/c₁)`. -/
def p1cptCA (p : S2 × S2 × S2) : ℂ × ℂ :=
  (nodeDef212_ccInv (p1cptC1 s p), nodeDef212_ccInv (p1cptCw s p / p1cptC1 s p))

/-- **The domain of the inversion on a corner chart**: the pair solver applies to
`((s, s', p_i), p_j)`, `p_k ∉ {q, G(-e₂)}`, `|c₁| < r₀`, `|w/c₁| < r₀`. -/
def P1cptCGood (p : S2 × S2 × S2) : Prop :=
  p1cfGood (1 / 4) (p1cptCx s p) p.2.2 ∧ p.1 ≠ p1cptCQ s p ∧
    p.1 ≠ p1cfMob (p1cptCm s p) (-pt 2) ∧ ‖p1cptC1 s p‖ < nodeDef212_r0 ∧
    ‖p1cptCw s p / p1cptC1 s p‖ < nodeDef212_r0

variable {s}

/-- **Inversion on a corner chart** (`p1cpt_C_invert`): on `P1cptCGood s`, with
`(a₁, a₂) = p1cptCA s p`, `q = p1cptCQ s p` and `G = M_{(s, s', q)}`: `a₁ ≠ 0`, `|a₁|, |a₂| < 1/2`,
`G(χ⁻¹ c(a₁)) = p_k`, `G(χ⁻¹(c(a₁)c(a₂))) = p_i`, `G(χ⁻¹(-i c(a₁)c(a₂))) = p_j`, `a₂ = 0` iff
`p_i = p_j`; every `(a₁', a₂', q')` with `a₁' ≠ 0`, `|a₁'|, |a₂'| < 1/2` and the same conditions
is `(a₁, a₂, q)`. -/
theorem p1cpt_C_invert {p : S2 × S2 × S2} (hp : P1cptCGood s p) :
    (p1cptCA s p).1 ≠ 0 ∧ ‖(p1cptCA s p).1‖ < 1 / 2 ∧ ‖(p1cptCA s p).2‖ < 1 / 2 ∧
      p1cptCm s p ∈ p1Conf3 ∧
      p1cfMob (p1cptCm s p) (nodeU_chart.symm (nodeDef212_cc (p1cptCA s p).1)) = p.1 ∧
      p1cfMob (p1cptCm s p) (nodeU_chart.symm
        (nodeDef212_cc (p1cptCA s p).1 * nodeDef212_cc (p1cptCA s p).2)) = p.2.1 ∧
      p1cfMob (p1cptCm s p) (nodeU_chart.symm
        (-Complex.I * (nodeDef212_cc (p1cptCA s p).1 * nodeDef212_cc (p1cptCA s p).2))) = p.2.2 ∧
      ((p1cptCA s p).2 = 0 ↔ p.2.2 = p.2.1) ∧
      ∀ (a₁ a₂ : ℂ) (q' : S2), a₁ ≠ 0 → ‖a₁‖ < 1 / 2 → ‖a₂‖ < 1 / 2 →
        (s.1, s.2, q') ∈ p1Conf3 →
        p1cfMob (s.1, s.2, q') (nodeU_chart.symm (nodeDef212_cc a₁)) = p.1 →
        p1cfMob (s.1, s.2, q') (nodeU_chart.symm (nodeDef212_cc a₁ * nodeDef212_cc a₂)) = p.2.1 →
        p1cfMob (s.1, s.2, q')
          (nodeU_chart.symm (-Complex.I * (nodeDef212_cc a₁ * nodeDef212_cc a₂))) = p.2.2 →
        (a₁, a₂) = p1cptCA s p ∧ q' = p1cptCQ s p := by
  obtain ⟨hg, hkq, hkn, h1, h2⟩ := hp
  obtain ⟨-, hQ, w1, w2, w0⟩ := p1cf_pair_spec le_rfl hg
  change p1cptCm s p ∈ p1Conf3 at hQ
  have hc1 : p1cptC1 s p ≠ 0 := p1cpt_chi_ne_zero hQ hkq hkn
  have e1 : nodeDef212_cc (p1cptCA s p).1 = p1cptC1 s p := nodeDef212_cc_ccInv h1
  have e2 : nodeDef212_cc (p1cptCA s p).2 = p1cptCw s p / p1cptC1 s p := nodeDef212_cc_ccInv h2
  have e12 : nodeDef212_cc (p1cptCA s p).1 * nodeDef212_cc (p1cptCA s p).2 = p1cptCw s p := by
    rw [e1, e2, mul_div_cancel₀ _ hc1]
  have hA1 : (p1cptCA s p).1 ≠ 0 := fun h => hc1 (by rw [← e1, h, nodeDef212_cc_zero])
  refine ⟨hA1, nodeDef212_norm_ccInv_lt h1, nodeDef212_norm_ccInv_lt h2, hQ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact p1cpt_mob_chi hQ hkn
  · rw [e12]; exact w1
  · rw [e12]; exact w2
  · change nodeDef212_ccInv (p1cptCw s p / p1cptC1 s p) = 0 ↔ _
    rw [p1cpt_ccInv_eq_zero_iff h2, div_eq_zero_iff, or_iff_left hc1]
    exact w0
  · intro a₁ a₂ q' ha0 ha₁ ha₂ hQ' k1 k2 k3
    have hn : ‖nodeDef212_cc a₁ * nodeDef212_cc a₂‖ < 1 / 4 := by
      rw [norm_mul]
      have u1 := p1cpt_norm_cc_lt ha₁
      have u2 := p1cpt_norm_cc_lt ha₂
      nlinarith [norm_nonneg (nodeDef212_cc a₁), norm_nonneg (nodeDef212_cc a₂)]
    obtain ⟨u1, u2⟩ := p1cf_pair_unique hg hn hQ' k2 k3
    have hq : q' = p1cptCQ s p := u2
    subst hq
    have v1 := p1cpt_chi_of_mob hQ k1
    change p1cptC1 s p = nodeDef212_cc a₁ at v1
    have hcc0 : nodeDef212_cc a₁ ≠ 0 := nodeDef212_cc_ne_zero ha0
    refine ⟨Prod.ext ?_ ?_, rfl⟩
    · change a₁ = nodeDef212_ccInv (p1cptC1 s p)
      rw [v1, nodeDef212_ccInv_cc]
    · change a₂ = nodeDef212_ccInv (p1cptCw s p / p1cptC1 s p)
      rw [v1, p1cptCw, ← u1, mul_div_cancel_left₀ _ hcc0, nodeDef212_ccInv_cc]

lemma p1cpt_C_continuous_x (s : S2 × S2) :
    Continuous fun p : S2 × S2 × S2 => ((p1cptCx s p, p.2.2) : (S2 × S2 × S2) × S2) :=
  (continuous_const.prodMk (continuous_const.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

lemma p1cpt_C_continuousAt_Q {p : S2 × S2 × S2} (hg : p1cfGood (1 / 4) (p1cptCx s p) p.2.2) :
    ContinuousAt (p1cptCQ s) p :=
  ((p1cf_continuousOn_Q le_rfl).continuousAt ((p1cf_isOpen_good _).mem_nhds hg)).comp
    (p1cpt_C_continuous_x s).continuousAt

lemma p1cpt_C_continuousAt_C1 {p : S2 × S2 × S2} (hp : P1cptCGood s p) :
    ContinuousAt (p1cptC1 s) p := by
  have hQ : p1cptCm s p ∈ p1Conf3 := (p1cf_pair_spec le_rfl hp.1).2.1
  have hm : ContinuousAt (fun p' => ((p1cptCm s p', p'.1) : (S2 × S2 × S2) × S2)) p :=
    (continuousAt_const.prodMk (continuousAt_const.prodMk (p1cpt_C_continuousAt_Q hp.1))).prodMk
      continuousAt_fst
  exact ContinuousAt.comp (g := fun q : (S2 × S2 × S2) × S2 => nodeU_chart (p1cfMobInv q.1 q.2))
    (f := fun p' => ((p1cptCm s p', p'.1) : (S2 × S2 × S2) × S2))
    (p1cpt_continuousAt_chiInv hQ hp.2.2.1) hm

lemma p1cpt_C_continuousAt_w {p : S2 × S2 × S2} (hg : p1cfGood (1 / 4) (p1cptCx s p) p.2.2) :
    ContinuousAt (p1cptCw s) p := by
  have h : ContinuousAt (fun p' : S2 × S2 × S2 => p1cfC (p1cptCx s p') p'.2.2) p :=
    ContinuousAt.comp (g := fun q : (S2 × S2 × S2) × S2 => p1cfC q.1 q.2)
      (f := fun p' : S2 × S2 × S2 => ((p1cptCx s p', p'.2.2) : (S2 × S2 × S2) × S2))
      (p1cf_continuousAt_C le_rfl hg) (p1cpt_C_continuous_x s).continuousAt
  exact h

/-- **The domain `P1cptCGood s` is open.** -/
theorem p1cpt_C_isOpen (s : S2 × S2) : IsOpen {p : S2 × S2 × S2 | P1cptCGood s p} := by
  refine isOpen_iff_forall_mem_open.2 fun p hp => ?_
  have hQ : p1cptCm s p ∈ p1Conf3 := (p1cf_pair_spec le_rfl hp.1).2.1
  have hg : ∀ᶠ p' in 𝓝 p, p1cfGood (1 / 4) (p1cptCx s p') p'.2.2 :=
    (p1cpt_C_continuous_x s).continuousAt.preimage_mem_nhds
      ((p1cf_isOpen_good _).mem_nhds hp.1)
  have hq := p1cpt_C_continuousAt_Q hp.1
  have h2 : ∀ᶠ p' in 𝓝 p, p'.1 ≠ p1cptCQ s p' :=
    p1cpt_eventually_ne continuousAt_fst hq hp.2.1
  have hmn : ContinuousAt (fun p' => p1cfMob (p1cptCm s p') (-pt 2)) p :=
    ContinuousAt.comp (g := fun q : (S2 × S2 × S2) × S2 => p1cfMob q.1 q.2)
      (f := fun p' => ((p1cptCm s p', -pt 2) : (S2 × S2 × S2) × S2))
      (p1cf_continuousAt_mob hQ _)
      ((continuousAt_const.prodMk (continuousAt_const.prodMk hq)).prodMk continuousAt_const)
  have h3 : ∀ᶠ p' in 𝓝 p, p'.1 ≠ p1cfMob (p1cptCm s p') (-pt 2) :=
    p1cpt_eventually_ne continuousAt_fst hmn hp.2.2.1
  have hc1 := p1cpt_C_continuousAt_C1 hp
  have h4 : ∀ᶠ p' in 𝓝 p, ‖p1cptC1 s p'‖ < nodeDef212_r0 :=
    hc1.norm.eventually (gt_mem_nhds hp.2.2.2.1)
  have hc10 : p1cptC1 s p ≠ 0 :=
    p1cpt_chi_ne_zero hQ hp.2.1 hp.2.2.1
  have h5 : ∀ᶠ p' in 𝓝 p, ‖p1cptCw s p' / p1cptC1 s p'‖ < nodeDef212_r0 :=
    ((p1cpt_C_continuousAt_w hp.1).div hc1 hc10).norm.eventually (gt_mem_nhds hp.2.2.2.2)
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 (hg.and (h2.and (h3.and (h4.and h5))))
  exact ⟨U, fun p' hp' => hU hp', hUo, hpU⟩

/-- **`(a₁, a₂)` and `q` depend continuously on the values** on `P1cptCGood s`. -/
theorem p1cpt_C_continuousOn (s : S2 × S2) :
    ContinuousOn (p1cptCA s) {p | P1cptCGood s p} ∧
      ContinuousOn (p1cptCQ s) {p | P1cptCGood s p} := by
  refine ⟨fun p hp => ?_, fun p hp => (p1cpt_C_continuousAt_Q hp.1).continuousWithinAt⟩
  have hc1 := p1cpt_C_continuousAt_C1 hp
  have hQ : p1cptCm s p ∈ p1Conf3 := (p1cf_pair_spec le_rfl hp.1).2.1
  have hc10 : p1cptC1 s p ≠ 0 := p1cpt_chi_ne_zero hQ hp.2.1 hp.2.2.1
  refine ContinuousAt.continuousWithinAt (ContinuousAt.prodMk ?_ ?_)
  · exact ContinuousAt.comp (g := nodeDef212_ccInv) (p1cpt_continuousAt_ccInv hp.2.2.2.1) hc1
  · exact ContinuousAt.comp (g := nodeDef212_ccInv) (p1cpt_continuousAt_ccInv hp.2.2.2.2)
      ((p1cpt_C_continuousAt_w hp.1).div hc1 hc10)

/-- **Round trip on a corner chart**: for `Q = (s, s', q) ∈ Conf₃`, `a₁ ≠ 0` and
`|a₁|, |a₂| < 1/2`, the values `(M_Q(χ⁻¹ c₁), M_Q(χ⁻¹(c₁c₂)), M_Q(χ⁻¹(-i c₁c₂)))`,
`cᵢ = c(aᵢ)`, lie in `P1cptCGood` and give back `(a₁, a₂, q)`. -/
theorem p1cpt_C_roundtrip (Q : p1Conf3) {a₁ a₂ : ℂ} (ha0 : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2)
    (ha₂ : ‖a₂‖ < 1 / 2) :
    P1cptCGood (Q.1.1, Q.1.2.1) (p1Mob Q (nodeU_chart.symm (nodeDef212_cc a₁)),
        p1Mob Q (nodeU_chart.symm (nodeDef212_cc a₁ * nodeDef212_cc a₂)),
        p1Mob Q (nodeU_chart.symm (-Complex.I * (nodeDef212_cc a₁ * nodeDef212_cc a₂)))) ∧
      p1cptCA (Q.1.1, Q.1.2.1) (p1Mob Q (nodeU_chart.symm (nodeDef212_cc a₁)),
        p1Mob Q (nodeU_chart.symm (nodeDef212_cc a₁ * nodeDef212_cc a₂)),
        p1Mob Q (nodeU_chart.symm (-Complex.I * (nodeDef212_cc a₁ * nodeDef212_cc a₂)))) =
        (a₁, a₂) ∧
      p1cptCQ (Q.1.1, Q.1.2.1) (p1Mob Q (nodeU_chart.symm (nodeDef212_cc a₁)),
        p1Mob Q (nodeU_chart.symm (nodeDef212_cc a₁ * nodeDef212_cc a₂)),
        p1Mob Q (nodeU_chart.symm (-Complex.I * (nodeDef212_cc a₁ * nodeDef212_cc a₂)))) =
        Q.1.2.2 := by
  set c₁ := nodeDef212_cc a₁
  set c₂ := nodeDef212_cc a₂
  have hr := nodeDef212_r0_pos
  have hr' := nodeDef212_r0_lt
  have n1 : ‖c₁‖ < nodeDef212_r0 := nodeDef212_norm_cc_lt ha₁
  have n2 : ‖c₂‖ < nodeDef212_r0 := nodeDef212_norm_cc_lt ha₂
  have hc10 : c₁ ≠ 0 := nodeDef212_cc_ne_zero ha0
  have hw : ‖c₁ * c₂‖ < 1 / 16 := by
    rw [norm_mul]
    nlinarith [norm_nonneg c₁, norm_nonneg c₂]
  have hw4 : ‖c₁ * c₂‖ < 1 / 4 := by linarith
  have hk : ‖nodeSa_kappa (c₁ * c₂)‖ < 1 / 4 := by
    have := p1cf_norm_kappa_le hw4
    linarith
  obtain ⟨hg, hC, hQ⟩ := p1cf_good_roundtrip Q hw4 hk
  set p : S2 × S2 × S2 := (p1Mob Q (nodeU_chart.symm c₁), p1Mob Q (nodeU_chart.symm (c₁ * c₂)),
    p1Mob Q (nodeU_chart.symm (-Complex.I * (c₁ * c₂))))
  have hCQ : p1cptCQ (Q.1.1, Q.1.2.1) p = Q.1.2.2 := hQ
  have hCw : p1cptCw (Q.1.1, Q.1.2.1) p = c₁ * c₂ := hC
  have hm : p1cptCm (Q.1.1, Q.1.2.1) p = Q.1 := by
    change (Q.1.1, Q.1.2.1, p1cptCQ (Q.1.1, Q.1.2.1) p) = Q.1
    rw [hCQ]
  have hmQ : p1cptCm (Q.1.1, Q.1.2.1) p ∈ p1Conf3 := by rw [hm]; exact Q.2
  have hM : ∀ y, p1cfMob (p1cptCm (Q.1.1, Q.1.2.1) p) y = p1Mob Q y := fun y => by
    rw [p1cfMob_of hmQ]; congr 1; exact Subtype.ext hm
  have hinj := p1Mob_injective Q
  have hC1 : p1cptC1 (Q.1.1, Q.1.2.1) p = c₁ := p1cpt_chi_of_mob hmQ (by rw [hM])
  refine ⟨⟨hg, ?_, ?_, ?_, ?_⟩, ?_, hCQ⟩
  · rw [hCQ]
    intro e
    exact sdlJ_chi_symm_ne_pt2 hc10 (hinj (e.trans (p1Mob_eval Q 2).symm))
  · intro e
    rw [hM] at e
    exact nodeSa_chi_symm_ne c₁ (hinj e)
  · rw [hC1]; exact n1
  · rw [hC1, hCw, mul_div_cancel_left₀ _ hc10]; exact n2
  · change (nodeDef212_ccInv (p1cptC1 (Q.1.1, Q.1.2.1) p),
      nodeDef212_ccInv (p1cptCw (Q.1.1, Q.1.2.1) p / p1cptC1 (Q.1.1, Q.1.2.1) p)) = (a₁, a₂)
    rw [hC1, hCw, mul_div_cancel_left₀ _ hc10, nodeDef212_ccInv_cc, nodeDef212_ccInv_cc]

end C

end GWMemoir
