import SFT.Filler.SectionCRLink

/-!
# The readings of the Cauchy–Riemann section, and the filled section

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. Near the centre the Cauchy–Riemann section, with values in the fibres `HatEq`, is read at every pair as the Cauchy–Riemann part
`crElH` of the filled operator with fixed parameters.

* `exists_sides`: the neck of a pair and its two sides.
* **`ReadsCRH`**: the section `A s(F(kfix p))` is read at every pair as `crElH`. The pair `crEl`, the first summand of `fillLvl`, ends with the projection `π̂_a`, the fibres are fixed by `𝑓̂_a ⊕̂_a`; `crElH` ends with the second
  projection. For `a = 0` both are the same, and `SectionCRHat` contains the comparison for `a ≠ 0`.
* **`exists_readsCRH`**: `ReadsCRH` holds on a neighbourhood of the centre, if `Θ'_j = (Dκ_j)⁻¹` near `K_j` (`LinkNear`).
* `fillLvlH`: the filled operator with `crPartH`; it is the isomorphism `gaugeOp` of the target applied to `fillLvl` (`fillLvlH_eq`).
* **`IsFilledSection`**, **`exists_isFilledSection`**: the filled section with the readings `fillLvlH`, without a hypothesis on the readings.
* `exists_isFilledSection_closed`: over a closed manifold it exists for every building in all levels.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient OrbitChart k_ne_zero)
open SFT.Orbit (dbarAt)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-! ## 1. The two sides of a pair -/

/-- **The neck of the pair `j`**: its two sides are the two half-cylinders of the pair. -/
theorem exists_sides (C : SecCoord X 𝒜 h) (j : Pr X.B) : ∃ (i : (NodedSurface.sigma X.Y).nodes) (σ : Bool), (∀ b, (X.𝓕.𝔅.necks X.hB).pt (i, xor σ b) = pairPt (j, b)) ∧ pairOf X i = j ∧
    ∀ p : (KSrc X 𝒜 h) 0, hatPar (C.fwd (inclK p)).1 i = aK C j p := by
  have hm : s(pairPt (j, false), pairPt (j, true)) ∈ (NodedSurface.sigma X.Y).nodes := by
    rcases j with z | e
    exacts [z.2.1, node_mem e]
  have h1 := necks_pair X.hB X.𝓕.𝔅 ⟨_, hm⟩
  have h2 : ∃ σ, ∀ b, (X.𝓕.𝔅.necks X.hB).pt (⟨_, hm⟩, xor σ b) = pairPt (j, b) := by
    rcases Sym2.eq_iff.1 h1 with h | h
    · exact ⟨true, fun b => by cases b; exacts [h.1.symm, h.2.symm]⟩
    · exact ⟨false, fun b => by cases b; exacts [h.1.symm, h.2.symm]⟩
  obtain ⟨σ, hσ⟩ := h2
  refine ⟨⟨_, hm⟩, σ, hσ, ?_, fun p => ?_⟩
  · obtain ⟨b', hb'⟩ := pairOf_spec X ⟨_, hm⟩ (xor σ false)
    exact congrArg Prod.fst (pairPt_injective X.hB (hb'.trans (hσ false)))
  · exact (pairGl_eq (C.fwd (inclK p)).1 j).symm.trans (C.T.pairGl_toG X.hβ C.M (inclK p).1 j)

/-- The functions `side` of the neck are the functions `pairSide` of the pair, up to a common sign. -/
lemma side_eq_pairSide {j : Pr X.B} {i : (NodedSurface.sigma X.Y).nodes} {σ : Bool} (h1 : ∀ b, (X.𝓕.𝔅.necks X.hB).pt (i, xor σ b) = pairPt (j, b)) (h2 : pairOf X i = j) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (b : Bool) (z : ℝ × ℝ) :
    side C i (xor σ b) η z = sideSgn σ • pairSide C j b η z := by
  have e1 : (X.𝓕.𝔅.necks X.hB).φ (i, xor σ b) = X.𝓕.𝔅.chart (pairPt (j, b)) := congrArg X.𝓕.𝔅.chart (h1 b)
  have e2 : sideSgn (xor σ b) = sideSgn σ * sideSgn (!b) := by cases σ <;> cases b <;> simp [sideSgn]
  rw [side, pairSide, h2, e2, mul_smul]
  simp only [neckPt, neckDs, e1]

/-- **The equations of the fibre for the functions of the pair**, `s ≥ R/2 + 1`. -/
lemma pairSide_far {j : Pr X.B} {i : (NodedSurface.sigma X.Y).nodes} {σ : Bool} (h1 : ∀ b, (X.𝓕.𝔅.necks X.hB).pt (i, xor σ b) = pairPt (j, b)) (h2 : pairOf X i = j) {η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {a : ℂ}
    (hH : HatEq X.β a (side C i true η) (side C i false η)) (b : Bool) (s t : ℝ) : (glLength a / 2 + 3 ≤ s → pairSide C j b η (s, t) = 0) ∧
      (0 ≤ s → glLength a / 2 + 1 ≤ s → s ≤ glLength a → pairSide C j b η (s, t) = X.β (s - glLength a / 2 - 2) • pairSide C j (!b) η (glLength a - s, glTwist a - t)) := by
  have h0 : sideSgn σ ≠ 0 := by cases σ <;> simp [sideSgn]
  constructor
  · intro hs
    have h3 : side C i (xor σ b) η (s, t) = 0 := by cases xor σ b; exacts [(hH.1 s t hs).2, (hH.1 s t hs).1]
    rw [side_eq_pairSide h1 h2] at h3
    exact (smul_eq_zero.1 h3).resolve_left h0
  · intro hs0 hs hs'
    have h3 : ∀ b', side C i b' η (s, t) = X.β (s - glLength a / 2 - 2) • side C i (!b') η (glLength a - s, glTwist a - t) := fun b' => by
      obtain ⟨h3, h4⟩ := hH.2 s t hs0 hs'
      cases b'
      · have e : X.β (glLength a / 2 - s) = 1 := X.hβ.one_of_le _ (by linarith)
        rw [e, one_smul, sub_self, zero_smul, add_zero] at h4; exact h4
      · have e : X.β (s - glLength a / 2) = 0 := X.hβ.zero_of_ge (by linarith)
        rw [e, zero_smul, zero_add, sub_zero, one_smul] at h3; exact h3
    have h4 := h3 (xor σ b)
    rw [show (!(xor σ b)) = xor σ (!b) by cases σ <;> cases b <;> rfl, side_eq_pairSide h1 h2, side_eq_pairSide h1 h2, smul_comm] at h4
    exact smul_right_injective _ h0 h4

/-! ## 2. The readings -/

variable (𝒵 : ∀ z, IfaceChart C z) (𝒩 : ∀ e, NodeChart C e)

/-- **The readings of the Cauchy–Riemann section at all pairs**, on `W ∩ {r ≥ 0}`: they are the Cauchy–Riemann parts `crElH` of the filled operators of the necks, with values in the fibres. -/
def ReadsCRH (Fc : FibreChange C) (D : X.CRData) (W : Set ((KSrc X 𝒜 h) 0)) (s₂ : ℝ) : Prop := ∀ j, ∀ p ∈ W ∩ kquad X 𝒜 h, ReadsPair C j s₂ (secK Fc D p) (crElH 𝒵 𝒩 j p)

/-- The glued map of `kfix p` is the glued map of the projection of the reading of `p`, for `s₁ ≤ s ≤ R/2 + 1`. -/
lemma neckG_kfix (p : (KSrc X 𝒜 h) 0) (j : Pr X.B) : aK C j (kfix C p) = aK C j p ∧ ((aK C j p ≠ 0 → C.T.s₁ ≤ glLength (aK C j p) / 2 - 1) → ∀ b (z : ℝ × ℝ), C.T.s₁ ≤ z.1 → (aK C j p ≠ 0 → z.1 < glLength (aK C j p) / 2 + 1) →
    neckG C j b (kfix C p) z = neckX C p.1.1 p.1.2.1 j b (pjE C p.1.1 p.1.2.1 j (readK C j p)) z) := by
  have e0 : readK C j (kfix C p) = C.T.rd j (C.T.md (fun j => pjE C p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))) (kerIncl X 𝒜 h 0 p.1.2.2)) := congrArg (fun q : (PSrc X 𝒜 h) 0 => C.T.rd j q.1.2.2) (inclK_kfix C p)
  have e1 : aK C j (kfix C p) = aX C p.1.1 p.1.2.1 j (pjE C p.1.1 p.1.2.1 j (readK C j p)) := by
    change glE _ _ p.1.1 p.1.2.1 j (readK C j (kfix C p)) = _
    rw [e0, C.T.glE_rd_md]
  have e2 : aX C p.1.1 p.1.2.1 j (pjE C p.1.1 p.1.2.1 j (readK C j p)) = aK C j p := glE_pjE C
  refine ⟨e1.trans e2, fun hl b z h1 h2 => ?_⟩
  have e3 : ∀ b (z : ℝ × ℝ), C.T.s₁ ≤ z.1 → hlf C.Λ (toRN (finrank ℝ E)) j b (readK C j (kfix C p)) z = hlf C.Λ (toRN (finrank ℝ E)) j b (pjE C p.1.1 p.1.2.1 j (readK C j p)) z := fun b z hz => by
    rw [e0]; exact C.T.hlf_md _ _ j b hz
  rw [neckG, neckX, e1.trans e2, e2]
  by_cases h0 : aK C j p = 0
  · rw [if_pos h0, if_pos h0, e3 b z h1]
  · have hl := hl h0
    have h2 := h2 h0
    -- the functions on the neck agree for `s₁ ≤ s ≤ R - s₁`
    have key : ∀ z : ℝ × ℝ, C.T.s₁ ≤ z.1 → C.T.s₁ ≤ glLength (aK C j p) - z.1 → nkE C.Λ (toRN (finrank ℝ E)) (kfix C p).1.1 (kfix C p).1.2.1 X.β j (readK C j (kfix C p)) z = nkE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 X.β j (pjE C p.1.1 p.1.2.1 j (readK C j p)) z := fun z a1 a2 => by
      rw [nkE, nkE, show glE C.Λ (toRN (finrank ℝ E)) (kfix C p).1.1 (kfix C p).1.2.1 j (readK C j (kfix C p)) = aK C j p from e1.trans e2, show glE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j (pjE C p.1.1 p.1.2.1 j (readK C j p)) = aK C j p from e2]
      exact nk_congr (e3 false z a1) (e3 true _ a2)
    rw [if_neg h0, if_neg h0]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      exact key z h1 (by linarith)
    · simp only [if_true]
      exact key _ (by simp only; linarith) (by simp only [sub_sub_cancel]; exact h1)

/-- **The Cauchy–Riemann section is read at all pairs as the Cauchy–Riemann part of the filled operator**, on a neighbourhood of the centre in `{r ≥ 0}`. -/
theorem exists_readsCRH (hL : LinkNear C) (Fc : FibreChange C) (D : X.CRData) : ∃ W ∈ 𝓝 (kcen X 𝒜 h), ∃ s₂, ReadsCRH 𝒵 𝒩 Fc D W s₂ := by
  classical
  obtain ⟨r, r0, s₃, hgood⟩ := exists_isGood 𝒵 𝒩 hL
  obtain ⟨ρ₀, r0', hkv⟩ := C.T.exists_kv C.M
  set s₂ := max s₃ (max (Fc.s₀ + 1) (C.T.s₁ + 1)) with hs₂
  have i1 : s₃ ≤ s₂ := le_max_left _ _
  have i2 : Fc.s₀ + 1 ≤ s₂ := (le_max_left _ _).trans (le_max_right _ _)
  have i3 : C.T.s₁ + 1 ≤ s₂ := (le_max_right _ _).trans (le_max_right _ _)
  have i4 := Fc.one_le
  obtain ⟨R, 𝒱, 𝓑, 𝓜, hO, -, -, r3, r4, -, -, -, -, -, -, -, -, -, m1, -, m3, -⟩ := C.exists_bundle_hat Fc D (Filter.univ_mem)
  obtain ⟨R', k1, k2, k3, k4, -⟩ := exists_retraction_fix_of C R r3 r4
  obtain ⟨-, O, hO', eO⟩ := R'.relOpen
  have hcO : kcen X 𝒜 h ∈ O := by
    have h1 : kcen X 𝒜 h ∈ R'.U := by rw [k4] at k3; exact k3.1
    rw [eO] at h1; exact h1.1
  have ht : Tendsto (fun p : (KSrc X 𝒜 h) 0 => (inclK p).1) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝[srcQ 𝒜 h] (srcCen X.v₀ 𝒜 h)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with p hp; exact hp⟩
    have h1 := (continuous_fst.comp continuous_inclK).tendsto (kcen X 𝒜 h)
    have h2 : (Prod.fst ∘ inclK) (kcen X 𝒜 h) = srcCen X.v₀ 𝒜 h := congrArg Prod.fst (inclK_kcen C)
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hev := ht.eventually (C.T.eventually_isSmall X.hβ C.M X.h₀ r0' one_pos)
  have hev2 := eventually_kfix Fc r0' one_pos (inter_mem (eventually_wC_near X r0) (eventually_neckLength X (2 * s₂ + 6)))
  refine ⟨_, inter_mem (hO'.mem_nhds hcO) (eventually_nhdsWithin_iff.1 (hev.and hev2)), s₂, fun j p ⟨⟨hpO, hp1⟩, hpq⟩ hk g hg b s t hst => ?_⟩
  obtain ⟨b1, -, b2, ⟨b4, b5⟩, b6⟩ := hp1 hpq
  have hd : DomK C p := ⟨hpq, b1.dom.1.1.1.2⟩
  set q := kfix C p with hq
  set w := C.fwd (inclK q) with hw
  have hqR : q ∈ R.retract := by
    have h1 := R'.apply_mem_retract (show p ∈ R'.U by rw [eO]; exact ⟨hpO, hpq⟩)
    rw [k4, k2] at h1; exact h1.2
  -- the equations of the fibre
  have hH := (m1 ⟨q, hqR⟩ (Fc.A w (D.s w))).1 ((𝓜.mem_K_iff_fib hqR).1 (𝓜.mem_K_iff.2 ⟨hqR, m3 q hqR⟩))
  obtain ⟨i, σ, n1, n2, n3⟩ := exists_sides C j
  obtain ⟨c1, c2⟩ := neckG_kfix (C := C) p j
  have hai : hatPar w.1 i = aK C j p := (n3 q).trans c1
  have hlong : aK C j p ≠ 0 → C.T.s₁ ≤ glLength (aK C j p) / 2 - 1 := b1.long j
  have c3 := c2 hlong
  set x' := pjE C p.1.1 p.1.2.1 j (readK C j p) with hx'
  have hax : aX C p.1.1 p.1.2.1 j x' = aK C j p := glE_pjE C
  obtain ⟨G, g1, g2, g3⟩ := crElX_values 𝒵 𝒩 hpq j (dmW_pjE (dmW_of_mem (hd.2 j))) (crE_pjE C hpq (hd.2 j))
  rw [← hx', hax] at g2 g3
  have hg' : IsRep hk (crElX 𝒵 𝒩 p.1.1 p.1.2.1 j x') g := by rw [hx', crElX_pjE 𝒵 𝒩 hpq j (hd.2 j)]; exact hg
  have hR3 : aK C j p ≠ 0 → 3 < glLength (aK C j p) / 2 := fun h0 => SFT.Orbit.three_lt_glLength h0 (norm_glE (hd.2 j))
  -- the values for `s < R/2 + 1`
  have key : ∀ b (z : ℝ × ℝ), s₂ ≤ z.1 → (aK C j p ≠ 0 → z.1 < glLength (aK C j p) / 2 + 1) → pairSide C j b (Fc.A w (D.s w)) z = g (!b) z := fun b z hz hz' => by
    obtain ⟨c₀, hc₀⟩ := glW_pair (C := C) (p := q) hpq hkv b6 b2.1 j b
    rw [c1] at hc₀
    have hz1 : C.T.s₁ < z.1 := by linarith
    have hs1 := C.T.one_le
    have hzR : ∀ z : ℝ × ℝ, (aK C j p ≠ 0 → z.1 < glLength (aK C j p) / 2 + 1) → aK C j p ≠ 0 → z.1 < glLength (aK C j p) := fun z h1 h0 => by linarith [h1 h0, hR3 h0]
    have hopen : ∀ᶠ r : ℝ × ℝ in 𝓝 z, C.T.s₁ < r.1 ∧ (aK C j p ≠ 0 → r.1 < glLength (aK C j p) / 2 + 1) := by
      refine (continuous_fst.continuousAt.eventually (lt_mem_nhds hz1)).and ?_
      by_cases h0 : aK C j p = 0
      · exact Eventually.of_forall fun _ h => absurd h0 h
      · exact (continuous_fst.continuousAt.eventually (gt_mem_nhds (hz' h0))).mono fun _ h _ => h
    have hG : ∀ r : ℝ × ℝ, C.T.s₁ < r.1 → (aK C j p ≠ 0 → r.1 < glLength (aK C j p) / 2 + 1) → (G b r).2 ∈ (C.Λ.ch j).target ∧ glW X w (pairPol X j b r) = ((G b r).1 + c₀, emC X.L ((C.Λ.ch j).symm (G b r).2)) := fun r h1 h2 => by
      have h3 := hc₀ r h1.le h2
      rw [c3 b r h1.le h2, g2 b r (by linarith) (hzR r h2)] at h3
      simp only [upT, ContinuousLinearEquiv.symm_apply_apply] at h3
      exact h3
    have hm : pairPol X j b z ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar w.1) := by
      obtain ⟨i, b', e1, e2⟩ := exists_side (C := C) j b
      rw [← e1]
      exact polar_mem_mid b2.1 (by linarith) (by rw [e2 q, c1]; exact hz')
    have hy : pairPol X j b z ∉ (endSystem δ X.hB).pts := (X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (j, b))).polar_notMem (by linarith)
    have h4 := hgood j b z (i1.trans hz) ((C.Λ.ch j).symm (G b z).2) (by
      have h5 := b4 b2.1 _ hy (mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom b2.1) hm)
      rwa [show wC X w (pairPol X j b z) = _ from congrArg Prod.snd (hG z hz1 hz').2] at h5)
    rw [pairSide_sec Fc D b2 j b (i2.trans hz) hm (hopen.mono fun r hr => hG r hr.1 hr.2) ((g1 b).differentiable one_ne_zero z) h4.1 (h4.2 p.1.2.1),
      g3 hk g hg' b z (by linarith) (hzR z hz')]
    split_ifs with h0
    · rw [one_smul]
    · rw [X.hβ.one_of_le _ (by linarith [hz' h0]), one_smul]
  change pairSide C j b (Fc.A w (D.s w)) (s, t) = g (!b) (s, t)
  by_cases hs : aK C j p ≠ 0 → s < glLength (aK C j p) / 2 + 1
  · exact key b (s, t) hst hs
  · push Not at hs
    obtain ⟨h0, hs⟩ := hs
    have hR := hR3 h0
    have hH' := hH i (by rw [show hatPar (C.fwd (inclK q)).1 i = _ from hai]; exact h0)
    rw [show hatPar (C.fwd (inclK q)).1 i = _ from hai] at hH'
    have hRl : 2 * s₂ + 6 ≤ glLength (aK C j p) := by have := b5 i (by rw [hai]; exact h0); rwa [hai] at this
    obtain ⟨f1, f2⟩ := pairSide_far n1 n2 hH' b s t
    obtain ⟨f3, f4⟩ := crElX_far 𝒵 𝒩 j (hd.2 j) h0 hg (!b) s t
    rcases le_or_gt (glLength (aK C j p) / 2 + 3) s with h3 | h3
    · rw [f1 h3, f3 h3]
    · rw [f2 (by linarith) hs (by linarith), f4 hs (by linarith), key (!b) _ (by simp only; linarith) fun _ => by simp only; linarith]

/-! ## 3. The filled section -/

section Two

variable {P ι K : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι] [Fintype K] [DecidableEq K] (N : NeckData P (Option ι) K) (Dx Dy : SFT.Orbit.CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
  (δ' : ℕ → ℝ) (h0 : 0 < δ' 0) (hmono : StrictMono δ') {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The filled operator with values in the fibre**: the Cauchy–Riemann part `crPartH` plus the filler. -/
def fillLvlH (m : ℕ) (v : P) (k : (pairSc (ℓ + 1) δ' h0.le hmono (Option ι)) m) : (pairSc ℓ δ' h0.le hmono (Option ι)) m :=
  crPartH N Dx Dy hℓ δ' h0 hmono hβ m v k + N.fillOp hℓ δ' h0.le hmono hβ v m k

/-- It is the isomorphism `Θ_a` of the target, applied to the filled operator `fillLvl`. -/
theorem fillLvlH_eq (m : ℕ) {v : P} (hv : v ∈ N.D ∩ N.C) (k : (pairSc (ℓ + 1) δ' h0.le hmono (Option ι)) m) :
    fillLvlH N Dx Dy hℓ δ' h0 hmono hβ m v k = gaugeOp δ' hmono hβ h0.le (N.a v) m (fillLvl N Dx Dy hℓ δ' h0 hmono hβ m v k) := (gaugeOp_fillLvl hv k).symm

end Two

variable (C) in
/-- **The form at an interface pair `z`**: `f(p)` is the filled operator `fillLvlH` at `v = (r, c^x, c^y, m, ϑ)`, applied to the reading of the section. `r = r_m` is the parameter of the interface of `z`; it is the same for all pairs of this interface. -/
def ReadsIfaceH (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W : Set ((KSrc X 𝒜 h) 0)) (s₂ : ℝ) (z : IfacePair X.B) : Prop :=
  ∃ (P : orbits H) (γ : EmbeddedLoop E Q) (c : OrbitChart E (γ.1 : S¹ → Q) (Fin (finrank ℝ E))) (A : (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))) (hA : ContDiff ℝ ∞ A),
    X.B.orbit z.1.1 = some P ∧ γ ∈ P.1.reps ∧ X.L.γ z.1.1 = γ.1 ∧ ⇑(C.κ z.1.1) = c.Φ ∧ c.Extends J A ∧
      ∀ p₀ : Par4, ∀ p ∈ W ∩ kquad X 𝒜 h, ∀ v : ℝ × Par4, cenPar p₀ v = (p.1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).1) →
        ReadsPair C (.inl z) s₂ (f p) (fillLvlH (c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀) (c.dataAt γ.2 hA P.1.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.1.k (contDiff_phY P.1.k p₀)) le_rfl (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _) (δ.wt_mono _) X.hβ 0 v
          (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).2))

variable (C) in
/-- **The form at a node `e` of a floor**: `f(p)` is the filled operator `fillLvlH` at `(a_e, w)`, where `w` is the value at the node in the chart, applied to the reading of the section. The value in the `ℝ`-direction does not occur. -/
def ReadsNodeH (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W : Set ((KSrc X 𝒜 h) 0)) (s₂ : ℝ) (e : FloorNode X.B) : Prop :=
  ∃ (A : ℂ × (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))) (hA : ContDiff ℝ ∞ A),
    (∀ᶠ q in 𝓝 (X.B.u (nodeL e)), ∀ a, IsChartJ J (C.κ (nodeL e)) (fun z => A (a, z)) q) ∧ (∀ a z, A (a, z) = A (0, z)) ∧
      ∀ p ∈ W ∩ kquad X 𝒜 h, ReadsPair C (.inr e) s₂ (f p) (fillLvlH (nodeVarNeck hA 0) (nodeVarData hA 0) (nodeVarData hA 0) le_rfl (δ.wt none) (δ.wt_pos _) (δ.wt_mono _) X.hβ 0
        (p.1.2.1 e, (toRN (finrank ℝ E)).symm (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) p).1.2) (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) p).2))

/-- **The conditions on the filled section**, on a neighbourhood `W` of the centre in `{r ≥ 0}`. `F = fwd ∘ inclK` is the chart by sections, `kfix` the retraction with fixed parameters, `A(w)` the change of the fibres, `s` the Cauchy–Riemann section. -/
structure IsFilledSection {C : SecCoord X 𝒜 h} (Fc : FibreChange C) (D : X.CRData) (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W : Set ((KSrc X 𝒜 h) 0)) (s₂ : ℝ) : Prop where
  isOpen : IsOpen W
  cen_mem : kcen X 𝒜 h ∈ W
  smooth : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (W ∩ kquad X 𝒜 h) f
  /-- on the retract it is the Cauchy–Riemann section -/
  eq_sec : ∀ p ∈ W ∩ C.kcore, f p = Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p)))
  /-- off the middle parts of the necks it is the section at the retracted parameter -/
  eq_core : ∀ p ∈ W ∩ kquad X 𝒜 h, ∀ y ∉ (endSystem δ X.hB).pts, (∀ i b, ∀ z : ℝ × ℝ, y = neckPt X i b z → hatPar (C.fwd (inclK p)).1 i ≠ 0 → z.1 ≤ glLength (hatPar (C.fwd (inclK p)).1 i) / 2 - 1) →
    evM 𝒜 h y (f p) = evM 𝒜 h y (Fc.A (C.fwd (inclK (kfix C p))) (D.s (C.fwd (inclK (kfix C p)))))
  iface : ∀ z, ReadsIfaceH C f W s₂ z
  node : ∀ e, ReadsNodeH C f W s₂ e

/-- **The filled section exists**, on a neighbourhood of the centre, if `Θ'_j = (Dκ_j)⁻¹` near `K_j`: the Cauchy–Riemann section at the retracted parameter plus the fillers of all necks. It is sc-smooth on `W ∩ {r ≥ 0}`,
equal to the Cauchy–Riemann section on the retract, unchanged off the necks and for `s ≤ R/2 - 1`, and it is read as `fillLvlH` at all pairs. -/
theorem exists_isFilledSection (hL : LinkNear C) (Fc : FibreChange C) (D : X.CRData) :
    ∃ (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W : Set ((KSrc X 𝒜 h) 0)) (s₂ : ℝ), IsFilledSection Fc D f W s₂ := by
  classical
  obtain ⟨𝒵⟩ : Nonempty (∀ z, IfaceChart C z) := ⟨fun z => (nonempty_ifaceChart C z).some⟩
  obtain ⟨𝒩⟩ : Nonempty (∀ e, NodeChart C e) := ⟨fun e => (nonempty_nodeChart C e).some⟩
  obtain ⟨W₁, hW₁, s₁, hr⟩ := exists_readsCRH 𝒵 𝒩 hL Fc D
  obtain ⟨R, 𝒱, 𝓑, hO, -, -, r3, r4, -, -, -, -, f1, -, -, -, -, -, -, b1, -, -, -⟩ := C.exists_bundle D (Filter.univ_mem)
  obtain ⟨R', k1, k2, k3, k4, -⟩ := exists_retraction_fix_of C R r3 r4
  obtain ⟨-, O, hO', eO⟩ := R'.relOpen
  obtain ⟨ρ₀, r0, -⟩ := C.T.exists_kv C.M
  have ht : Tendsto (fun p : (KSrc X 𝒜 h) 0 => (inclK p).1) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝[srcQ 𝒜 h] (srcCen X.v₀ 𝒜 h)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with p hp; exact hp⟩
    have h1 := (continuous_fst.comp continuous_inclK).tendsto (kcen X 𝒜 h)
    have h2 : (Prod.fst ∘ inclK) (kcen X 𝒜 h) = srcCen X.v₀ 𝒜 h := congrArg Prod.fst (inclK_kcen C)
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hev := ht.eventually (C.T.eventually_isSmall X.hβ C.M X.h₀ r0 one_pos)
  have hcO : kcen X 𝒜 h ∈ O := by
    have h1 : kcen X 𝒜 h ∈ R'.U := by rw [k4] at k3; exact k3.1
    rw [eO] at h1; exact h1.1
  obtain ⟨W, w1, w2, w3⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem hW₁ (hO'.mem_nhds hcO)) (eventually_nhdsWithin_iff.1 hev))
  have hd : ∀ p ∈ W ∩ kquad X 𝒜 h, DomK C p := fun p hp => ⟨hp.2, ((w1 hp.1).2 hp.2).dom.1.1.1.2⟩
  have hU := (isRelOpen_kquad w2).isScDomain
  have hUR : W ∩ kquad X 𝒜 h ⊆ R'.U := fun p hp => by rw [eO]; exact ⟨(w1 hp.1).1.2, hp.2⟩
  -- the insertion operators
  choose T hT using fun j => exists_insE C Fc j (wtP_pos X j).le (wtP_mono X j) (w_pairPt X j)
  have hk : 2 ≤ 2 + 0 := le_rfl
  let _ : Fintype (Pr X.B) := Fintype.ofFinite _
  -- the summands are zero off the middle parts
  have hz : ∀ p ∈ W ∩ kquad X 𝒜 h, ∀ j, ∀ y ∉ (endSystem δ X.hB).pts, (∀ b z, 0 < z.1 → y = pairPol X j b z → aK C j p ≠ 0 → z.1 ≤ glLength (aK C j p) / 2 - 1) → evM 𝒜 h y (T j 0 (fillEl 𝒵 𝒩 j p)) = 0 := fun p hp j y hy hc => by
    obtain ⟨g, hg⟩ := exists_isRep_one hk (fillEl 𝒵 𝒩 j p)
    exact (hT j hk _ g hg).2 y hy fun b z hz0 e => fillEl_values 𝒵 𝒩 (hd p hp) hk hg (!b) hz0 (hc b z hz0 e)
  have hs0 := Fc.one_le
  refine ⟨fun p => secK Fc D p + ∑ j, T j 0 (fillEl 𝒵 𝒩 j p), W, max s₁ (Fc.s₀ + 2), ?_⟩
  -- the readings at all pairs
  have hrd : ∀ j, ∀ p ∈ W ∩ kquad X 𝒜 h, ReadsPair C j (max s₁ (Fc.s₀ + 2)) (secK Fc D p + ∑ j, T j 0 (fillEl 𝒵 𝒩 j p)) (crElH 𝒵 𝒩 j p + fillEl 𝒵 𝒩 j p) := fun j p hp => by
    have h1 : ReadsPair C j (max s₁ (Fc.s₀ + 2)) (secK Fc D p) (crElH 𝒵 𝒩 j p) := fun hk g hg b s t hst => hr j p ⟨(w1 hp.1).1.1, hp.2⟩ hk g hg b s t ((le_max_left _ _).trans hst)
    have h2 : ReadsPair C j (max s₁ (Fc.s₀ + 2)) (T j 0 (fillEl 𝒵 𝒩 j p)) (fillEl 𝒵 𝒩 j p) := fun hk g hg b s t hst => (hT j hk _ g hg).1 b (s, t) ((le_max_right _ _).trans hst)
    have h3 := (h1.add (lt_max_of_lt_right (by linarith)) h2).add_off (η' := ∑ j' ∈ Finset.univ.erase j, T j' 0 (fillEl 𝒵 𝒩 j' p)) fun b z hz1 => by
      have hz0 : 0 ≤ z.1 := by linarith [(le_max_right s₁ (Fc.s₀ + 2)).trans hz1]
      rw [map_sum]
      refine Finset.sum_eq_zero fun j' hj' => hz p hp j' _ ((X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (j, b))).polar_notMem hz0) fun b' z' hz' e => ?_
      exact absurd e fun e => Set.disjoint_left.1 (disc_disjoint X.𝓕.𝔅 X.hB (q := (j, b)) (q' := (j', b')) fun e' => (Finset.ne_of_mem_erase hj') (congrArg Prod.fst e').symm)
        (polar_mem_disc _ hz0) (by rw [show (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) z = pairPol X j' b' z' from e]; exact polar_mem_disc _ hz'.le)
    rw [add_assoc, Finset.add_sum_erase _ (fun j => T j 0 (fillEl 𝒵 𝒩 j p)) (Finset.mem_univ j)] at h3
    exact h3
  refine ⟨w2, w3, ?_, fun p hp => ?_, fun p hp y hy hc => ?_, fun z => ?_, fun e => ?_⟩
  · -- smoothness
    have g1 : IsScSmooth (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) (W ∩ kquad X 𝒜 h) R' := R'.isScSmooth.of_subset hU hUR
    have g2 : ∀ p ∈ W ∩ kquad X 𝒜 h, R' p ∈ R.retract := fun p hp => by
      have := R'.apply_mem_retract (hUR hp)
      rw [k4] at this; exact this.2
    have g3 : MapsTo R' (W ∩ kquad X 𝒜 h) R.U := fun p hp => R.retract_subset (g2 p hp)
    have g4 := IsScSmooth.comp hU R.isScDomain f1 g1 g3
    have g5 : IsScSmooth (E := KSrc X 𝒜 h) (F := X.Fm) (W ∩ kquad X 𝒜 h) fun p => D.s (C.fwd (inclK (R' p))) := (IsScSmooth.comp hU R.isScDomain b1 g1 g3).congr hU fun p hp => by
      exact congrArg (fun q => D.s (C.fwd (inclK q))) (R.apply_eq_self_of_mem_retract (g2 p hp))
    have g6 : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (W ∩ kquad X 𝒜 h) (secK Fc D) :=
      (IsScSmooth.comp hU (relOpen_tgtSet.prod_univ X.Fm).isScDomain Fc.smooth_A.zero (g4.scPair hU g5) fun p hp => ⟨mem_tgtSet (hO _ (g2 p hp)), mem_univ _⟩).congr hU fun p _ => by
        change Fc.A (C.fwd (inclK (R' p))) (D.s (C.fwd (inclK (R' p)))) = _
        rw [k2]; rfl
    exact g6.add hU (IsScSmooth.finsetSum hU _ fun j _ => IsScSmooth.comp hU (isScDomain_univ _) ((T j).isScSmooth (isScDomain_univ _)) (smooth_fillEl 𝒵 𝒩 hU hd j) (mapsTo_univ _ _))
  · -- on the retract
    have h1 : p ∈ W ∩ kquad X 𝒜 h := ⟨hp.1, (C.mem_kcore_iff.1 hp.2).1⟩
    have h2 : ∀ j, fillEl 𝒵 𝒩 j p = 0 := fun j => fillEl_core 𝒵 𝒩 (hd p h1) (hp.2.2 j)
    change secK Fc D p + ∑ j, T j 0 (fillEl 𝒵 𝒩 j p) = _
    rw [Finset.sum_eq_zero fun j _ => by rw [h2 j, map_zero], add_zero, secK, kfix_eq_self C hp.2]
  · -- off the middle parts of the necks
    rw [map_add, map_sum, Finset.sum_eq_zero fun j _ => hz p hp j y hy fun b z hz0 e ha => ?_, add_zero]; · rfl
    obtain ⟨i, b', h1, h2⟩ := exists_side (C := C) j b
    rw [← h2 p] at ha ⊢
    exact hc i b' z (e.trans (h1 z).symm) ha
  · -- the interface pairs
    refine ⟨(𝒵 z).P, (𝒵 z).γ, (𝒵 z).c, (𝒵 z).A, (𝒵 z).hA, (𝒵 z).orbit, (𝒵 z).rep, (𝒵 z).loop, (𝒵 z).chart, (𝒵 z).ext, fun p₀ p hp v hv => ?_⟩
    have h1 : cenPar p₀ v = cenPar 0 (vIf C z p) := hv.trans (by rw [cenPar, zero_add]; rfl)
    have h2 := hrd (.inl z) p hp
    have h4 : vIf C z p ∈ ((𝒵 z).nk 0).D ∩ ((𝒵 z).nk 0).C := (𝒵 z).mem_D (hd p hp)
    have h5 : v ∈ ((𝒵 z).nk p₀).D ∩ ((𝒵 z).nk p₀).C := by
      refine ⟨?_, ?_⟩
      · change cenPar p₀ v ∈ corePar _
        rw [h1]; exact h4.1
      · change 0 ≤ (cenPar p₀ v).1
        rw [h1]; exact h4.2
    have h3 := (𝒵 z).fillLvl_shift h1 (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).2)
    have h6 : ((𝒵 z).nk p₀).a v = ((𝒵 z).nk 0).a (vIf C z p) := congrArg (coreGl (𝒵 z).P.1.T) h1
    change ReadsPair C (.inl z) _ _ (fillLvlH ((𝒵 z).nk p₀) _ _ _ _ _ _ _ _ _ _)
    rw [fillLvlH_eq _ _ _ _ _ _ _ _ _ h5, h3, h6, ← fillLvlH_eq _ _ _ _ _ _ _ _ _ h4]; exact h2
  · -- the nodes
    exact ⟨(𝒩 e).A, (𝒩 e).hA, (𝒩 e).near, (𝒩 e).indep, fun p hp => hrd (.inr e) p hp⟩

/-- **Over a closed manifold the filled section exists**: for every building in all levels there are data `X`, `𝒜`, `C` with `LinkNear C`, and for all these data, every change of the fibres and every Cauchy–Riemann section
there is a filled section on a neighbourhood of the centre. -/
theorem exists_isFilledSection_closed [CompactSpace Q] (hn : 2 ≤ n) (α : Building H 3 (δ.δ 0).δ) (hl : ∀ m, α.IsLevel δ m) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (C : SecCoord X 𝒜 h), X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ LinkNear C ∧
      ∀ (Fc : FibreChange C) (D : X.CRData), ∃ (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W : Set ((KSrc X 𝒜 h) 0)) (s₂ : ℝ), IsFilledSection Fc D f W s₂ := by
  obtain ⟨X, 𝒜, h, h1, h2, -, C, hC⟩ := α.exists_secCoord_near hn hl hβ
  exact ⟨X, 𝒜, h, C, h1, h2, hC, fun Fc D => exists_isFilledSection hC Fc D⟩

end SFT.Filler
