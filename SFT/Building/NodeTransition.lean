import GWMemoir.General.DomainFamilyProfile
import GWMemoir.General.LiftedFormBlocks
import Polyfold.Chapter2.LevelsWeak
import SFT.Building.DecoratedNodes
import SFT.Building.NodeCoretraction
import SFT.Building.PunctureTransition

/-!
# The transition at a node

Fish–Hofer, *Polyfold constructions for SFT*; the third step of the proof that the transitions are sc-smooth, at a nodal pair with gluing parameter `a = 0` at the
given point.  HWZ, *Applications of Polyfold Theory I*, Theorem 2.57 and Appendix 5.1, for maps with values in `ℝ × ℝᴺ`.

The old map is given by the gluing parameter `a`, the value `b` at the node and a remainder `h ∈ H^{3,δ}`; the domain isomorphism has on the neck the form `(A^x, A^y, U)`
of `DecoratedNodes.lean`, and the new map is `(-σ) ∗ (u ∘ φ⁻¹)`.

* `length_twist_of_gluingConst`, `endMap_rev`: the lengths, the twists and the domain isomorphism from the two ends of the neck.
* **`exists_nodeFamily`**: `⊕_a(h) ∘ φ⁻¹` is the glued remainder of two sc-smooth families, through `a = 0`.
* `nodeLow`, `nodeUp`: the element read from the lower and the upper disk; `crd_nodeX`, `crd_nodeY`: it is the element `(b, h)` of the space of `NodeCoretraction.lean`.
* `NodeData`: the data; `a'` with `c(a') = c(a) e^{-(A^x + A^y)}`, `b' = (-σ) ∗ b`.
* **`exists_nodeLift`**: the new element has sc-smooth coordinates `(a', b', h')`, for a given remainder `g` on the collars, and is determined by its description.
* **`exists_nodeTransition`**: the same for the new map itself, which is sc-smooth away from the node.
* **`NeckFamily.exists_nodeData`**: the data for a family of isomorphisms with `NeckFactorAt`.
* `exists_node_example`: an example.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.General GWMemoir.Comp51

noncomputable section

namespace SFT

/-! ## 1. The two gluing parameters -/

section Params

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `c(a) = c(a') e^{α + α'}` in terms of the lengths and the twists. -/
lemma length_twist_of_gluingConst {a a' α α' : ℂ} (h : gluingConst a = gluingConst a' * Complex.exp (α + α')) (ha' : a' ≠ 0) :
    a ≠ 0 ∧ glLength a' = glLength a - (polL α).1 - (polL α').1 ∧ ∃ n : ℤ, glTwist a' = glTwist a - (polL α).2 - (polL α').2 + n := by
  have ha : a ≠ 0 := fun h0 => by
    rw [h0, gluingConst_zero, eq_comm, mul_eq_zero, gluingConst_eq_zero_iff] at h
    exact h.elim ha' (Complex.exp_ne_zero _)
  rw [gluingConst_eq ha, gluingConst_eq ha', Complex.exp_add, ← mul_assoc, ← expPolar_add_polL, ← expPolar_add_polL] at h
  obtain ⟨n, hn⟩ := eq_add_int_of_expPolar_eq h.symm
  have h1 := congrArg Prod.fst hn
  have h2 := congrArg Prod.snd hn
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  exact ⟨ha, by linarith, n, by linarith⟩

/-- In the coordinates `(R - s, ϑ - t)` the map `endMap A^x U` is `endMap A^y (revU U)`. -/
theorem endMap_rev {a a' : ℂ} {Ax Ay : W → ℂ} {U : W × (ℂ × ℂ) → ℂ} {w : W} (h : gluingConst a = gluingConst a' * Complex.exp (Ax w + Ay w))
    (ha' : a' ≠ 0) (p : ℝ × ℝ) : ∃ n : ℤ, endMap Ay (revU U) w a' (glLength a' - p.1, glTwist a' - p.2) =
      (glLength a - (endMap Ax U w a' p).1, glTwist a - (endMap Ax U w a' p).2 + n) := by
  obtain ⟨-, hl, n, hn⟩ := length_twist_of_gluingConst h ha'
  have hz : expPolar p ≠ 0 := expPolar_ne_zero' p
  have hc : gluingConst a' ≠ 0 := fun h => ha' (gluingConst_eq_zero_iff.1 h)
  have e1 : expPolar (glLength a' - p.1, glTwist a' - p.2) = gluingConst a' / expPolar p := by
    rw [gluingConst_eq ha']; exact expPolar_sub (glLength a', glTwist a') p
  have e2 : gluingConst a' / (gluingConst a' / expPolar p) = expPolar p := by field_simp
  refine ⟨n, ?_⟩
  rw [endMap, e1, e2, endMap, revU]
  simp only [map_neg]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_neg]; rw [hl]; ring
  · simp only [Prod.snd_add, Prod.snd_neg]; rw [hn]; ring

end Params

/-! ## 2. The families at both ends -/

section Family

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma endDiff_zero (β : ℝ → ℝ) (M : ℕ) (A : W → ℂ) (U : W × (ℂ × ℂ) → ℂ) (w : W) (a a' : ℂ) (c m : ℝ) (F₁ F₂ : ℝ × ℝ → Tgt N) (p : ℝ × ℝ) :
    endDiff (fun _ => (0 : RN N)) 0 0 β M A U w a a' c m F₁ F₂ p = wideGlue β M a F₁ F₂ (endMap A U w a' p) := by
  have e : ∀ q q' : ℝ × ℝ, stdEnd (fun _ => (0 : RN N)) 0 0 c m q = stdEnd (fun _ => (0 : RN N)) 0 0 c m q' := fun q q' => by
    simp [stdEnd]
  rw [endDiff, e _ (p + polL (A w)), sub_self, zero_add]

variable [FiniteDimensional ℝ W] (hδ : ∀ m, δ m < 2 * Real.pi) {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')
  {O : Set (X 0)} (hO : IsOpen O) {x₀ : X 0} (hx₀ : x₀ ∈ O)

include hδ hβ hβ' hO hx₀ in
/-- **The transition at a node, in coordinates** (12.1, Step 3).  Let `θ`, `h` and the gluing parameters `a`, `a'` be sc-smooth near `x₀`, `a'(x₀) = 0`, and let
`A^x`, `A^y`, `U` be smooth near `θ(x₀)`, `(θ(x₀), 0)`, `U(w, 0) = 0`, with `c(a) = c(a') e^{A^x(θ) + A^y(θ)}`.  Then near `x₀` there are sc-smooth families
`H₁`, `H₂` of continuous functions on the cylinder and a number `T₁` such that

* for `a' ≠ 0` the glued remainder of `H₁`, `H₂` is `⊕_a(h) ∘ φ⁻¹` for `T₁ ≤ s̃ ≤ R' - T₁`;
* for `a' = 0` the two functions are `h^x ∘ φ⁻¹` and `h^y ∘ φ⁻¹` for `s̃ ≥ T₁` and `-s̃' ≥ T₁`. -/
theorem exists_nodeFamily {Ax Ay : W → ℂ} {U : W × (ℂ × ℂ) → ℂ} {a a' : X 0 → ℂ} {h : X 0 → (orbitSc N δ h0 hmono) 0} {θ : X 0 → W}
    (hAx : ∀ᶠ w in 𝓝 (θ x₀), ContDiffAt ℝ ∞ Ax w) (hAy : ∀ᶠ w in 𝓝 (θ x₀), ContDiffAt ℝ ∞ Ay w)
    (hU : ∀ᶠ z in 𝓝 (θ x₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z) (hU0 : ∀ᶠ w in 𝓝 (θ x₀), U (w, 0) = 0)
    (ha : IsScSmooth (F := ScBanach.const ℂ) O a) (ha' : IsScSmooth (F := ScBanach.const ℂ) O a') (hh : IsScSmooth O h)
    (hθ : IsScSmooth (F := ScBanach.const W) O θ) (h0' : a' x₀ = 0)
    (hrel : ∀ x ∈ O, gluingConst (a x) = gluingConst (a' x) * Complex.exp (Ax (θ x) + Ay (θ x))) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧
      ∃ (T₁ : ℝ) (H₁ H₂ : X 0 → ℝ × ℝ → Tgt N), 1 ≤ T₁ ∧ IsScCyl δ h0 hmono 3 O₁ H₁ ∧ IsScCyl δ h0 hmono 3 O₁ H₂ ∧ ∀ x ∈ O₁,
        (Continuous (H₁ x) ∧ Continuous (H₂ x) ∧ (∀ s t, H₁ x (s, t + 1) = H₁ x (s, t)) ∧ ∀ s t, H₂ x (s, t + 1) = H₂ x (s, t)) ∧
        (a' x ≠ 0 → ∀ p : ℝ × ℝ, T₁ ≤ p.1 → p.1 ≤ glLength (a' x) - T₁ →
            1 ≤ (endMap Ax U (θ x) (a' x) p).1 ∧ (endMap Ax U (θ x) (a' x) p).1 ≤ glLength (a x) - 1 ∧
            β' (p.1 - glLength (a' x) / 2) • H₁ x p + β' (-(p.1 - glLength (a' x) / 2)) • H₂ x (glLength (a' x) - p.1, glTwist (a' x) - p.2) =
              neckRem β (a x) (h x) (endMap Ax U (θ x) (a' x) p)) ∧
        (a' x = 0 → ∀ p : ℝ × ℝ, T₁ ≤ p.1 →
          (1 ≤ (endMap Ax U (θ x) 0 p).1 ∧ H₁ x p = cylX (h x) (endMap Ax U (θ x) 0 p)) ∧
          (1 ≤ (endMap Ay (revU U) (θ x) 0 p).1 ∧ H₂ x p = cylY (h x) (endMap Ay (revU U) (θ x) 0 p))) := by
  have ca := continuousAt_of_isScSmooth hO hx₀ ha
  have cθ := continuousAt_of_isScSmooth hO hx₀ hθ
  have a0 : a x₀ = 0 := gluingConst_eq_zero_iff.1 (by rw [hrel x₀ hx₀, h0', gluingConst_zero, zero_mul])
  have small : ∀ ε > 0, ∀ᶠ x in 𝓝 x₀, ‖a x‖ < ε := fun ε hε =>
    ca.norm.eventually (gt_mem_nhds (by beta_reduce; rw [a0, norm_zero]; exact hε))
  -- the bound for the difference of the lengths
  set C : ℝ := |(polL (Ax (θ x₀))).1 + (polL (Ay (θ x₀))).1| + 1 with hC
  have cL : ContinuousAt (fun x => |(polL (Ax (θ x))).1 + (polL (Ay (θ x))).1|) x₀ := by
    have h1 : ContinuousAt (fun x => polL (Ax (θ x))) x₀ :=
      polL.continuous.continuousAt.comp (ContinuousAt.comp (g := Ax) hAx.self_of_nhds.continuousAt cθ)
    have h2 : ContinuousAt (fun x => polL (Ay (θ x))) x₀ :=
      polL.continuous.continuousAt.comp (ContinuousAt.comp (g := Ay) hAy.self_of_nhds.continuousAt cθ)
    exact (h1.fst.add h2.fst).abs
  have e6 : ∀ᶠ x in 𝓝 x₀, |(polL (Ax (θ x))).1 + (polL (Ay (θ x))).1| < C := cL.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨O₄, hO₄s, hO₄, hx₄⟩ := _root_.mem_nhds_iff.1 ((hO.eventually_mem hx₀).and ((small (1 / 2) (by norm_num)).and e6))
  have hsO : O₄ ⊆ O := fun x hx => (hO₄s hx).1
  have hd₄ := isScDomain_open (X := X) hO₄
  have hh₄ := IsScSmooth.of_subset hd₄ hsO hh
  have ha₄ := IsScSmooth.of_subset hd₄ hsO ha
  have ha₄' := IsScSmooth.of_subset hd₄ hsO ha'
  have hθ₄ := IsScSmooth.of_subset hd₄ hsO hθ
  have zm : IsScSmooth (F := ScBanach.const ℝ) O₄ fun _ : X 0 => (0 : ℝ) := isScSmooth_const_val hd₄ (0 : ℝ)
  -- the two ends
  have sw : Continuous fun z : W × (ℂ × ℂ) => (z.1, (z.2.2, z.2.1)) := by fun_prop
  have hUr : ∀ᶠ z in 𝓝 (θ x₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ (revU U) z :=
    ((sw.tendsto (θ x₀, 0)).eventually hU).mono fun z hz => (ContDiffAt.comp z hz (by fun_prop)).neg
  have hU0r : ∀ᶠ w in 𝓝 (θ x₀), revU U (w, 0) = 0 := hU0.mono fun w hw => neg_eq_zero.2 hw
  obtain ⟨Ox, hOx, hxx, hOxs, Mx, Tx, hTx, H₁, hH₁, hv₁⟩ := exists_endFamily (N := N) (h0 := h0) (hmono := hmono) hδ hβ hβ'
    (γ := fun _ => 0) contDiff_const (fun _ => rfl) 0 0 hO₄ hx₄ (c := fun _ => 0) (F₁ := fun x => cylX (h x)) (F₂ := fun x => cylY (h x))
    hAx hU hU0 hθ₄ ha₄ ha₄' zm (fun x hx => (hO₄s hx).2.1) h0' C (isScCyl_cylX hd₄ hh₄)
    (isScCyl_cylY hd₄ hh₄) (fun x _ => continuous_cylX _) (fun x _ => continuous_cylY _) (fun x _ => cylX_per _) (fun x _ => cylY_per _) 1
  obtain ⟨Oy, hOy, hxy, hOys, My, Ty, hTy, H₂, hH₂, hv₂⟩ := exists_endFamily (N := N) (h0 := h0) (hmono := hmono) hδ hβ hβ'
    (γ := fun _ => 0) contDiff_const (fun _ => rfl) 0 0 hO₄ hx₄ (c := fun _ => 0) (F₁ := fun x => cylY (h x)) (F₂ := fun x => cylX (h x))
    hAy hUr hU0r hθ₄ ha₄ ha₄' zm (fun x hx => (hO₄s hx).2.1) h0' C (isScCyl_cylY hd₄ hh₄)
    (isScCyl_cylX hd₄ hh₄) (fun x _ => continuous_cylY _) (fun x _ => continuous_cylX _) (fun x _ => cylY_per _) (fun x _ => cylX_per _) 1
  simp only [endDiff_zero] at hv₁ hv₂
  obtain ⟨O₁, hO₁s, hO₁, hx₁⟩ := _root_.mem_nhds_iff.1 ((hOx.eventually_mem hxx).and ((hOy.eventually_mem hxy).and
    (small (stepRad (Mx + My + 1)) (stepRad_pos _))))
  have hd₁ := isScDomain_open (X := X) hO₁
  have k₁ : O₁ ⊆ Ox := fun x hx => (hO₁s hx).1
  have k₂ : O₁ ⊆ Oy := fun x hx => (hO₁s hx).2.1
  have k₄ : O₁ ⊆ O₄ := k₁.trans hOxs
  refine ⟨O₁, hO₁, hx₁, k₄.trans hsO, max Tx Ty, H₁, H₂, hTx.trans (le_max_left _ _),
    hH₁.mono hd₁ k₁ (IsScSmooth.of_subset hd₁ k₁), hH₂.mono hd₁ k₂ (IsScSmooth.of_subset hd₁ k₂), fun x hx => ?_⟩
  obtain ⟨c1, c2, -, c4⟩ := hv₁ x (k₁ hx)
  obtain ⟨d1, d2, -, d4⟩ := hv₂ x (k₂ hx)
  have hR := hrel x (hsO (k₄ hx))
  refine ⟨⟨c1, d1, c2, d2⟩, fun hne' p hp1 hp2 => ?_, fun hz p hp => ?_⟩
  · obtain ⟨hne, hl, -⟩ := length_twist_of_gluingConst hR hne'
    have hlC : glLength (a' x) ≤ glLength (a x) + C := by
      have := (abs_lt.1 (hO₄s (k₄ hx)).2.2).1
      rw [hl]; linarith
    have hbig : (Mx : ℝ) + My + 1 < glLength (a x) / 2 := by
      have := lt_half_glLength hne (hO₁s hx).2.2
      exact this
    have hMx : (0 : ℝ) ≤ Mx := Nat.cast_nonneg _
    have hMy : (0 : ℝ) ≤ My := Nat.cast_nonneg _
    have x1 := c4 p ((le_max_left Tx Ty).trans hp1)
    have y1 := d4 (glLength (a' x) - p.1, glTwist (a' x) - p.2) (by simp only; linarith [le_max_right Tx Ty])
    obtain ⟨n, hn⟩ := endMap_rev hR hne' (U := U) p
    have e : ∀ y, 1 - β y = β (-y) := fun y => by have := hβ.symm y; linarith
    set q := endMap Ax U (θ x) (a' x) p with hq
    have E1 : H₁ x p = β' (p.1 - glLength (a' x) / 2 - 2) • neckRem β (a x) (h x) q := by
      rw [x1.2, endWt, if_neg hne']
      by_cases hc : p.1 ≤ glLength (a' x) / 2 + 3
      · rw [wideGlue_eq hβ hne ((x1.1 fun _ => hc).2 hne' hlC), neckRem, e]
      · rw [cutoff_eq_zero hβ' (by linarith), zero_smul, zero_smul]
    have E2 : H₂ x (glLength (a' x) - p.1, glTwist (a' x) - p.2) =
        β' (glLength (a' x) - p.1 - glLength (a' x) / 2 - 2) • neckRem β (a x) (h x) q := by
      rw [y1.2, endWt, if_neg hne']
      by_cases hc : glLength (a' x) - p.1 ≤ glLength (a' x) / 2 + 3
      · rw [wideGlue_eq hβ hne ((y1.1 fun _ => hc).2 hne' hlC), neckRem, e, hn]
        simp only
        rw [periodic_cyl (cylY_per (h x)) n, show glTwist (a x) - (glTwist (a x) - q.2 + n) = q.2 + ((-n : ℤ) : ℝ) by push_cast; ring,
          periodic_cyl (cylX_per (h x)) (-n), sub_sub_cancel, show glLength (a x) - q.1 - glLength (a x) / 2 = -(q.1 - glLength (a x) / 2) by ring,
          neg_neg, add_comm (β (-(q.1 - glLength (a x) / 2)) • _)]
      · rw [cutoff_eq_zero hβ' (by linarith), zero_smul, zero_smul]
    have B : 1 ≤ q.1 ∧ q.1 ≤ glLength (a x) - 1 := by
      have hn1 := congrArg Prod.fst hn
      simp only at hn1
      by_cases hc : p.1 ≤ glLength (a' x) / 2 + 3
      · obtain ⟨z1, z2⟩ := x1.1 fun _ => hc
        have z3 := z2 hne' hlC
        exact ⟨z1, by linarith⟩
      · obtain ⟨z1, z2⟩ := y1.1 fun _ => by simp only; linarith
        have z3 := z2 hne' hlC
        rw [hn1] at z1 z3
        exact ⟨by linarith, by linarith⟩
    refine ⟨B.1, B.2, ?_⟩
    rw [E1, E2, show glLength (a' x) - p.1 - glLength (a' x) / 2 - 2 = -(p.1 - glLength (a' x) / 2) - 2 by ring, smul_smul, smul_smul,
      mul_comm (β' (p.1 - glLength (a' x) / 2)), β2_mul hβ', mul_comm (β' (-(p.1 - glLength (a' x) / 2))), β2_mul hβ', ← add_smul,
      add_comm (β' (p.1 - glLength (a' x) / 2)), hβ'.symm, one_smul]
  · have z0 : a x = 0 := gluingConst_eq_zero_iff.1 (by rw [hR, hz, gluingConst_zero, zero_mul])
    have x1 := c4 p ((le_max_left Tx Ty).trans hp)
    have y1 := d4 p ((le_max_right Tx Ty).trans hp)
    rw [hz] at x1 y1
    refine ⟨⟨(x1.1 fun h' => absurd rfl h').1, ?_⟩, ⟨(y1.1 fun h' => absurd rfl h').1, ?_⟩⟩
    · rw [x1.2, endWt, if_pos rfl, one_smul, wideGlue, if_pos z0]
    · rw [y1.2, endWt, if_pos rfl, one_smul, wideGlue, if_pos z0]

end Family

/-! ## 3. The transition at one node -/

section Node

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- `u^x = b + h^x`, in the coordinates `(s, t)`. -/
def nodeX (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : Tgt N := b + valP h (upP p)

/-- `u^y = b + h^y`, in the coordinates `(-s', -t')`. -/
def nodeY (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : Tgt N := b + valN h (dnP p)

/-- **The map on the neck** `Z_a`: `⊕_a(u^x, u^y)(s, t) = β(s - R/2) u^x(s, t) + β(-(s - R/2)) u^y(s - R, t - ϑ)`. -/
def nodeZ (β : ℝ → ℝ) (a : ℂ) (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : Tgt N :=
  β (p.1 - glLength a / 2) • nodeX b h p + β (-(p.1 - glLength a / 2)) • nodeY b h (glLength a - p.1, glTwist a - p.2)

/-- The element read from the lower disk: `u^x` for `a = 0`, and `⊕_a(u^x, u^y)` for `a ≠ 0`. -/
def nodeLow (β : ℝ → ℝ) (a : ℂ) (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : Tgt N :=
  if a = 0 then nodeX b h p else nodeZ β a b h p

/-- The element read from the upper disk: `u^y` for `a = 0`, and `⊕_a(u^x, u^y)` for `a ≠ 0`. -/
def nodeUp (β : ℝ → ℝ) (a : ℂ) (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : Tgt N :=
  if a = 0 then nodeY b h p else nodeZ β a b h (glLength a - p.1, glTwist a - p.2)

lemma nodeZ_eq {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) :
    nodeZ β a b h p = b + (β (p.1 - glLength a / 2) • valP h (upP p) +
      β (-(p.1 - glLength a / 2)) • valN h (dnP (glLength a - p.1, glTwist a - p.2))) := by
  have e : b = β (p.1 - glLength a / 2) • b + β (-(p.1 - glLength a / 2)) • b := by rw [← add_smul, add_comm (β _), hβ.symm, one_smul]
  conv_rhs => rw [e]
  rw [nodeZ, nodeX, nodeY, smul_add, smul_add]
  abel

lemma nodeZ_eq_neckRem {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0) {p : ℝ × ℝ} (h1 : 1 ≤ p.1)
    (h2 : p.1 ≤ glLength a - 1) : nodeZ β a b h p = b + neckRem β a h p := by
  rw [nodeZ_eq hβ, neckRem, cylX_eq _ h1, cylY_eq _ (by simp only; linarith)]

/-- The coordinates of `u^x` are the ones of the element `(b, h)` of the space at the nodal pair. -/
theorem crd_nodeX (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) (i : Option (Fin N)) : crd i (nodeX b h p) =
    endX (ι := Option (Fin N)) (le_refl 2 |>.trans (by norm_num : 2 ≤ 3)) ((fun i => crd i b, unswapSc N δ h0 hmono 0 h) : (nodSc 3 δ h0 hmono (Option (Fin N))) 0) (upP p) i := by
  rw [nodeX, crd_add, valP, crd_ofCrd]; rfl

/-- The coordinates of `u^y` are the ones of the element `(b, h)` of the space at the nodal pair. -/
theorem crd_nodeY (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) (i : Option (Fin N)) : crd i (nodeY b h p) =
    endY (ι := Option (Fin N)) (le_refl 2 |>.trans (by norm_num : 2 ≤ 3)) ((fun i => crd i b, unswapSc N δ h0 hmono 0 h) : (nodSc 3 δ h0 hmono (Option (Fin N))) 0) (dnP p) i := by
  rw [nodeY, crd_add, valN, crd_ofCrd]; rfl

/-- **The data of a transition at one node**: the old gluing parameter `a`, the value `b` at the node and the remainder `h` of the old map, a parameter `θ` of
the domain isomorphism, the shift `σ` of the floor, and the functions `A^x`, `A^y`, `U` of the normal form of the domain isomorphism on the neck. -/
structure NodeData (N : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (X : ScBanach) (W : Type) where
  a : X 0 → ℂ
  b : X 0 → Tgt N
  h : X 0 → (orbitSc N δ h0 hmono) 0
  θ : X 0 → W
  σ : X 0 → ℝ
  Ax : W → ℂ
  Ay : W → ℂ
  U : W × (ℂ × ℂ) → ℂ

variable {X : ScBanach} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace NodeData

variable (d : NodeData N δ h0 hmono X W)

/-- The factor `e^{-(A^x + A^y)}`. -/
def fac (x : X 0) : ℂ := Complex.exp (-(d.Ax (d.θ x) + d.Ay (d.θ x)))

/-- **The new gluing parameter**: `c(a') = c(a) e^{-(A^x + A^y)}`. -/
def a' (x : X 0) : ℂ := mulPar (d.a x, d.fac x)

/-- The new value at the node. -/
def b' (x : X 0) : Tgt N := tShift (-d.σ x) (d.b x)

/-- The inverse of the domain isomorphism on the neck, in the coordinates `(s, t)` of the lower disk. -/
def φx (x : X 0) (c : ℂ) (p : ℝ × ℝ) : ℝ × ℝ := endMap d.Ax d.U (d.θ x) c p

/-- The inverse of the domain isomorphism on the neck, in the coordinates `(-s', -t')` of the upper disk. -/
def φy (x : X 0) (c : ℂ) (p : ℝ × ℝ) : ℝ × ℝ := endMap d.Ay (revU d.U) (d.θ x) c p

/-- The data are sc-smooth near `x₀`, `a(x₀) = 0`, and `U(w, 0) = 0`. -/
structure SmoothAt [FiniteDimensional ℝ W] (O : Set (X 0)) (x₀ : X 0) : Prop where
  isOpen : IsOpen O
  mem : x₀ ∈ O
  a : IsScSmooth (F := ScBanach.const ℂ) O d.a
  b : IsScSmooth (F := ScBanach.const (Tgt N)) O d.b
  h : IsScSmooth O d.h
  θ : IsScSmooth (F := ScBanach.const W) O d.θ
  σ : IsScSmooth (F := ScBanach.const ℝ) O d.σ
  Ax : ∀ᶠ w in 𝓝 (d.θ x₀), ContDiffAt ℝ ∞ d.Ax w
  Ay : ∀ᶠ w in 𝓝 (d.θ x₀), ContDiffAt ℝ ∞ d.Ay w
  U : ∀ᶠ z in 𝓝 (d.θ x₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ d.U z
  U_zero : ∀ᶠ w in 𝓝 (d.θ x₀), d.U (w, 0) = 0
  a_zero : d.a x₀ = 0

variable (β : ℝ → ℝ)

/-- **The new map near a node.**  `v^x` and `v^y` are the new map, read from the lower and from the upper disk; for `s̃ ≥ S₁` it is `(-σ) ∗ (u ∘ φ⁻¹)`. -/
structure IsNewMap (S₁ : ℝ) (x : X 0) (vx vy : ℝ × ℝ → Tgt N) : Prop where
  neck : d.a' x ≠ 0 → ∀ p : ℝ × ℝ, S₁ ≤ p.1 → p.1 ≤ glLength (d.a' x) - S₁ →
    vx p = tShift (-d.σ x) (nodeZ β (d.a x) (d.b x) (d.h x) (d.φx x (d.a' x) p))
  glued : d.a' x ≠ 0 → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < glLength (d.a' x) → vy p = vx (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2)
  neckX : d.a' x = 0 → ∀ p : ℝ × ℝ, S₁ ≤ p.1 → vx p = tShift (-d.σ x) (nodeX (d.b x) (d.h x) (d.φx x 0 p))
  neckY : d.a' x = 0 → ∀ p : ℝ × ℝ, S₁ ≤ p.1 → vy p = tShift (-d.σ x) (nodeY (d.b x) (d.h x) (d.φy x 0 p))

lemma IsNewMap.mono {β : ℝ → ℝ} {d : NodeData N δ h0 hmono X W} {S₁ S₂ : ℝ} {x : X 0} {vx vy : ℝ × ℝ → Tgt N} (h : d.IsNewMap β S₁ x vx vy) (hS : S₁ ≤ S₂) :
    d.IsNewMap β S₂ x vx vy :=
  ⟨fun hz p h1 h2 => h.neck hz p (hS.trans h1) (by linarith), h.glued, fun hz p h1 => h.neckX hz p (hS.trans h1), fun hz p h1 => h.neckY hz p (hS.trans h1)⟩

/-- **The transformed element at a node**: the new map for `s̃ ≥ S₁`, which on the collars `s̃ ≤ S₂` is `b' + g`. -/
structure IsTransition (S₁ S₂ : ℝ) (g : (orbitSc N δ h0 hmono) 0) (x : X 0) (vx vy : ℝ × ℝ → Tgt N) : Prop extends d.IsNewMap β S₁ x vx vy where
  collarX : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S₂ → vx p = nodeX (d.b' x) g p
  collarY : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S₂ → vy p = nodeY (d.b' x) g p

end NodeData

lemma tShift_add_right (c : ℝ) (b v : Tgt N) : tShift c (b + v) = tShift c b + v :=
  Prod.ext (add_right_comm b.1 v.1 c) rfl

variable [FiniteDimensional ℝ W] (d : NodeData N δ h0 hmono X W) {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') {O : Set (X 0)} {x₀ : X 0}

include hβ hβ' in
/-- **The transition at a node** (12.1, Step 3).  Let the data be sc-smooth near `x₀`, `a(x₀) = 0`, and all `δ_m < 2π`.  Then there is a number `T₁` such that for
every `S ≥ T₁` there is a neighbourhood `O₁` of `x₀` with the following properties.
1. `a'` and `b'` are sc-smooth on `O₁`, `c(a) = c(a') e^{A^x + A^y}`, and `a' = 0` iff `a = 0`.
2. For every sc-smooth function `g` with values in `H^{3,δ}` there is an sc-smooth `h'` such that `(a', b', h')` represents the transformed element on the necks
   `s̃ ≥ S + 1` and has the remainder `g` for `s̃ ≤ S`, and
3. every pair of functions which is the transformed element on the necks `s̃ ≥ S` and has the remainder `g` for `s̃ ≤ S + 1` is the one of `(a', b', h')`. -/
theorem exists_nodeLift (hδ : ∀ m, δ m < 2 * Real.pi) (hd : d.SmoothAt O x₀) :
    ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ S, T₁ ≤ S → ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧
      IsScSmooth (F := ScBanach.const ℂ) O₁ d.a' ∧ IsScSmooth (F := ScBanach.const (Tgt N)) O₁ d.b' ∧
      (∀ x ∈ O₁, gluingConst (d.a x) = gluingConst (d.a' x) * Complex.exp (d.Ax (d.θ x) + d.Ay (d.θ x)) ∧ (d.a' x = 0 ↔ d.a x = 0) ∧ ‖d.a' x‖ < stepRad 3) ∧
      ∀ O₂ ⊆ O₁, IsOpen O₂ → ∀ g : X 0 → (orbitSc N δ h0 hmono) 0, IsScSmooth O₂ g → ∃ h' : X 0 → (orbitSc N δ h0 hmono) 0, IsScSmooth O₂ h' ∧
        ∀ x ∈ O₂, d.IsTransition β (S + 1) S (g x) x (nodeLow β' (d.a' x) (d.b' x) (h' x)) (nodeUp β' (d.a' x) (d.b' x) (h' x)) ∧
          ∀ vx vy, d.IsTransition β S (S + 1) (g x) x vx vy → ∀ p : ℝ × ℝ, 0 ≤ p.1 → (d.a' x ≠ 0 → p.1 < glLength (d.a' x)) →
            vx p = nodeLow β' (d.a' x) (d.b' x) (h' x) p ∧ vy p = nodeUp β' (d.a' x) (d.b' x) (h' x) p := by
  have cθ := continuousAt_of_isScSmooth hd.isOpen hd.mem hd.θ
  have ca := continuousAt_of_isScSmooth hd.isOpen hd.mem hd.a
  -- the new gluing parameter
  let F : ℂ × W → ℂ × ℂ := fun q => (q.1, Complex.exp (-(d.Ax q.2 + d.Ay q.2)))
  have hF : ∀ᶠ q in 𝓝 ((0 : ℂ), d.θ x₀), ContDiffAt ℝ ∞ F q := by
    have s := (continuous_snd : Continuous (Prod.snd : ℂ × W → W)).tendsto ((0 : ℂ), d.θ x₀)
    filter_upwards [s.eventually hd.Ax, s.eventually hd.Ay] with q h1 h2
    exact contDiffAt_fst.prodMk ((Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp q
      ((ContDiffAt.comp q h1 contDiffAt_snd).add (ContDiffAt.comp q h2 contDiffAt_snd)).neg)
  have hF1 : ∀ᶠ q in 𝓝 ((0 : ℂ), d.θ x₀), ‖gluingConst (F q).1 * (F q).2‖ < 1 := by
    have h1 : ContinuousAt (fun q => ‖gluingConst (F q).1 * (F q).2‖) ((0 : ℂ), d.θ x₀) :=
      ((ContinuousAt.comp (g := gluingConst) (f := fun q => (F q).1) contDiff_gluingConst.continuous.continuousAt hF.self_of_nhds.continuousAt.fst).mul hF.self_of_nhds.continuousAt.snd).norm
    exact h1.eventually (gt_mem_nhds (by beta_reduce; rw [gluingConst_zero, zero_mul, norm_zero]; exact one_pos))
  obtain ⟨V, hVs, hV, hV0⟩ := _root_.mem_nhds_iff.1 (hF.and hF1)
  have hmV : ContDiffOn ℝ ∞ (fun q => mulPar (F q)) V := fun q hq =>
    (ContDiffAt.comp (g := mulPar) (f := F) q (contDiffAt_mulPar (Complex.exp_ne_zero _) (hVs hq).2) (hVs hq).1).contDiffWithinAt
  have cp : ContinuousAt (fun x => (d.a x, d.θ x)) x₀ := ca.prodMk cθ
  obtain ⟨O₃, hO₃s, hO₃, hx₃⟩ := _root_.mem_nhds_iff.1 ((hd.isOpen.eventually_mem hd.mem).and
    (cp.eventually (hV.mem_nhds (by beta_reduce; rw [hd.a_zero]; exact hV0))))
  have hd₃ := isScDomain_open (X := X) hO₃
  have k₃ : O₃ ⊆ O := fun x hx => (hO₃s hx).1
  have R₃ : ∀ {F : ScBanach} {f : X 0 → F 0}, IsScSmooth O f → IsScSmooth O₃ f := fun h => IsScSmooth.of_subset hd₃ k₃ h
  have ha' : IsScSmooth (F := ScBanach.const ℂ) O₃ d.a' :=
    isScSmooth_contDiffOn_comp hd₃ (isScSmooth_pairConst hd₃ (R₃ hd.a) (R₃ hd.θ)) hV hmV fun x hx => (hO₃s hx).2
  have hb' : IsScSmooth (F := ScBanach.const (Tgt N)) O₃ d.b' :=
    isScSmooth_contDiff_comp hd₃ (isScSmooth_pairConst hd₃ (R₃ hd.σ) (R₃ hd.b)) (g := fun q : ℝ × Tgt N => tShift (-q.1) q.2)
      (by unfold tShift; fun_prop)
  have hrel : ∀ x ∈ O₃, gluingConst (d.a x) = gluingConst (d.a' x) * Complex.exp (d.Ax (d.θ x) + d.Ay (d.θ x)) := fun x hx => by
    have h1 := gluingConst_mulPar (Complex.exp_ne_zero _) (hVs (hO₃s hx).2).2
    rw [NodeData.a', NodeData.fac]
    refine Eq.trans ?_ (congrArg (· * _) h1).symm
    simp only [F]
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have h0' : d.a' x₀ = 0 := by rw [NodeData.a', hd.a_zero, mulPar_zero_left]
  obtain ⟨O₂, hO₂, hx₂, hs₂, T₁, H₁, H₂, hT₁, hH₁, hH₂, key⟩ := exists_nodeFamily hδ hβ hβ' hO₃ hx₃ hd.Ax hd.Ay hd.U hd.U_zero (R₃ hd.a) ha' (R₃ hd.h)
    (R₃ hd.θ) h0' hrel
  refine ⟨T₁, hT₁, fun S hS => ?_⟩
  obtain ⟨O₁, hO₁s, hO₁, hx₁⟩ := _root_.mem_nhds_iff.1 ((hO₂.eventually_mem hx₂).and
    (((continuousAt_of_isScSmooth hO₃ hx₃ ha').norm.eventually (gt_mem_nhds (by beta_reduce; rw [h0', norm_zero]; exact stepRad_pos 3))).and
    ((continuousAt_of_isScSmooth hO₃ hx₃ ha').norm.eventually (gt_mem_nhds (by beta_reduce; rw [h0', norm_zero]; exact stepRad_pos ⌈S + 2⌉₊)))))
  have hd₁ := isScDomain_open (X := X) hO₁
  have k₁ : O₁ ⊆ O₂ := fun x hx => (hO₁s hx).1
  have k₁₃ := k₁.trans hs₂
  refine ⟨O₁, hO₁, hx₁, k₁₃.trans k₃, IsScSmooth.of_subset hd₁ k₁₃ ha', IsScSmooth.of_subset hd₁ k₁₃ hb', fun x hx => ⟨hrel x (k₁₃ hx), ?_, (hO₁s hx).2.1⟩,
    fun O' hO'₁ hO' g hg => ?_⟩
  · have h1 := hrel x (k₁₃ hx)
    exact ⟨fun h => gluingConst_eq_zero_iff.1 (by rw [h1, h, gluingConst_zero, zero_mul]), fun h => by rw [NodeData.a', h, mulPar_zero_left]⟩
  have hd' := isScDomain_open (X := X) hO'
  have k' := hO'₁.trans k₁
  obtain ⟨h', hh', hv⟩ := exists_collar hd' (hH₁.mono hd' k' (IsScSmooth.of_subset hd' k')) (hH₂.mono hd' k' (IsScSmooth.of_subset hd' k'))
    (fun x hx => (key x (k' hx)).1.1) (fun x hx => (key x (k' hx)).1.2.1) (fun x hx => (key x (k' hx)).1.2.2.1)
    (fun x hx => (key x (k' hx)).1.2.2.2) hg S
  refine ⟨h', hh', fun x hx => ?_⟩
  obtain ⟨-, kp, kn⟩ := key x (k' hx)
  have hS1 : 1 ≤ S := hT₁.trans hS
  -- the values of `h'`
  have vL : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S → valP (h' x) (upP p) = valP (g x) (upP p) ∧ valN (h' x) (dnP p) = valN (g x) (dnP p) := fun p h1 h2 => by
    obtain ⟨u1, u2⟩ := hv x hx p h1
    rw [edge_zero (by linarith), zero_smul, add_zero] at u1 u2
    exact ⟨u1, u2⟩
  have vR : ∀ p : ℝ × ℝ, S + 1 ≤ p.1 → valP (h' x) (upP p) = H₁ x p ∧ valN (h' x) (dnP p) = H₂ x p := fun p h1 => by
    obtain ⟨u1, u2⟩ := hv x hx p (by linarith)
    rw [edge_one (by linarith), one_smul] at u1 u2
    rw [cylX_eq _ (by linarith)] at u1
    rw [cylY_eq _ (by linarith)] at u2
    exact ⟨u1.trans (by abel), u2.trans (by abel)⟩
  have vM : ∀ p : ℝ × ℝ, S ≤ p.1 → (valP (g x) (upP p) = H₁ x p → valP (h' x) (upP p) = valP (g x) (upP p)) ∧
      (valN (g x) (dnP p) = H₂ x p → valN (h' x) (dnP p) = valN (g x) (dnP p)) := fun p h1 => by
    obtain ⟨u1, u2⟩ := hv x hx p (by linarith)
    rw [cylX_eq _ (by linarith)] at u1
    rw [cylY_eq _ (by linarith)] at u2
    exact ⟨fun h => by rw [u1, ← h, sub_self, smul_zero, add_zero], fun h => by rw [u2, ← h, sub_self, smul_zero, add_zero]⟩
  by_cases hz : d.a' x = 0
  · -- the node
    have L : nodeLow β' (d.a' x) (d.b' x) (h' x) = nodeX (d.b' x) (h' x) := funext fun p => if_pos hz
    have R : nodeUp β' (d.a' x) (d.b' x) (h' x) = nodeY (d.b' x) (h' x) := funext fun p => if_pos hz
    have EX : ∀ p : ℝ × ℝ, S ≤ p.1 → d.b' x + H₁ x p = tShift (-d.σ x) (nodeX (d.b x) (d.h x) (d.φx x 0 p)) := fun p hp => by
      obtain ⟨⟨e1, e2⟩, -⟩ := kn hz p (by linarith)
      rw [e2, cylX_eq _ e1, nodeX, tShift_add_right]; rfl
    have EY : ∀ p : ℝ × ℝ, S ≤ p.1 → d.b' x + H₂ x p = tShift (-d.σ x) (nodeY (d.b x) (d.h x) (d.φy x 0 p)) := fun p hp => by
      obtain ⟨-, ⟨e1, e2⟩⟩ := kn hz p (by linarith)
      rw [e2, cylY_eq _ e1, nodeY, tShift_add_right]; rfl
    rw [L, R]
    refine ⟨⟨⟨fun h => absurd hz h, fun h => absurd hz h, fun _ p hp => ?_, fun _ p hp => ?_⟩, fun p h1 h2 => ?_, fun p h1 h2 => ?_⟩, fun vx vy hw p hp _ => ⟨?_, ?_⟩⟩
    · rw [← EX p (by linarith), nodeX, (vR p hp).1]
    · rw [← EY p (by linarith), nodeY, (vR p hp).2]
    · rw [nodeX, nodeX, (vL p h1 h2).1]
    · rw [nodeY, nodeY, (vL p h1 h2).2]
    · rcases le_total p.1 S with h | h
      · rw [hw.collarX p hp (by linarith), nodeX, nodeX, (vL p hp h).1]
      have e1 := (hw.neckX hz p h).trans (EX p h).symm
      rcases le_total p.1 (S + 1) with h2 | h2
      · have e2 := hw.collarX p hp h2
        rw [e2, nodeX, nodeX, (vM p h).1 (add_left_cancel (e2.symm.trans e1))]
      · rw [e1, nodeX, (vR p h2).1]
    · rcases le_total p.1 S with h | h
      · rw [hw.collarY p hp (by linarith), nodeY, nodeY, (vL p hp h).2]
      have e1 := (hw.neckY hz p h).trans (EY p h).symm
      rcases le_total p.1 (S + 1) with h2 | h2
      · have e2 := hw.collarY p hp h2
        rw [e2, nodeY, nodeY, (vM p h).2 (add_left_cancel (e2.symm.trans e1))]
      · rw [e1, nodeY, (vR p h2).2]
  · -- the neck
    have L : nodeLow β' (d.a' x) (d.b' x) (h' x) = nodeZ β' (d.a' x) (d.b' x) (h' x) := funext fun p => if_neg hz
    have R : ∀ p, nodeUp β' (d.a' x) (d.b' x) (h' x) p = nodeZ β' (d.a' x) (d.b' x) (h' x) (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2) :=
      fun p => if_neg hz
    have hbig : S + 2 < glLength (d.a' x) / 2 := (Nat.le_ceil _).trans_lt (lt_half_glLength hz (hO₁s (hO'₁ hx)).2.2)
    have E : ∀ q : ℝ × ℝ, S ≤ q.1 → q.1 ≤ glLength (d.a' x) - S → d.b' x +
          (β' (q.1 - glLength (d.a' x) / 2) • H₁ x q + β' (-(q.1 - glLength (d.a' x) / 2)) • H₂ x (glLength (d.a' x) - q.1, glTwist (d.a' x) - q.2)) =
        tShift (-d.σ x) (nodeZ β (d.a x) (d.b x) (d.h x) (d.φx x (d.a' x) q)) := fun q h1 h2 => by
      obtain ⟨e1, e2, e3⟩ := kp hz q (by linarith) (by linarith)
      rw [e3, NodeData.φx, nodeZ_eq_neckRem hβ _ _ e1 e2, tShift_add_right]; rfl
    have GLo : ∀ (k : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ), p.1 ≤ S + 1 → nodeZ β' (d.a' x) (d.b' x) k p = nodeX (d.b' x) k p := fun k p h2 => by
      rw [nodeZ_eq hβ', hβ'.one_of_le _ (by linarith), hβ'.zero_of_ge (by linarith), one_smul, zero_smul, add_zero]; rfl
    have GU : ∀ (k : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ), p.1 ≤ S + 1 →
        nodeZ β' (d.a' x) (d.b' x) k (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2) = nodeY (d.b' x) k p := fun k p h2 => by
      rw [nodeZ_eq hβ', hβ'.zero_of_ge (by simp only; linarith), hβ'.one_of_le _ (by simp only; linarith), one_smul, zero_smul, zero_add]
      simp only [sub_sub_cancel]; rfl
    have GM : ∀ q : ℝ × ℝ, S + 1 ≤ q.1 → q.1 ≤ glLength (d.a' x) - (S + 1) → nodeZ β' (d.a' x) (d.b' x) (h' x) q =
        tShift (-d.σ x) (nodeZ β (d.a x) (d.b x) (d.h x) (d.φx x (d.a' x) q)) := fun q h1 h2 => by
      rw [nodeZ_eq hβ', (vR q h1).1, (vR _ (by simp only; linarith)).2]
      exact E q (by linarith) (by linarith)
    have uniq : ∀ vx vy, d.IsTransition β S (S + 1) (g x) x vx vy → ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < glLength (d.a' x) →
        vx p = nodeZ β' (d.a' x) (d.b' x) (h' x) p := fun vx vy hw q hq hq' => by
      rcases le_total q.1 (S + 1) with h | h
      · rw [GLo _ q h, hw.collarX q hq h]
        rcases le_total q.1 S with h2 | h2
        · rw [nodeX, nodeX, (vL q hq h2).1]
        · have e1 := (hw.neck hz q h2 (by linarith)).trans (E q h2 (by linarith)).symm
          rw [hβ'.one_of_le _ (by linarith), hβ'.zero_of_ge (by linarith), one_smul, zero_smul, add_zero, hw.collarX q hq h, nodeX] at e1
          rw [nodeX, nodeX, (vM q h2).1 (add_left_cancel e1)]
      rcases le_total q.1 (glLength (d.a' x) - (S + 1)) with h1 | h1
      · rw [GM q h h1, hw.neck hz q (by linarith) (by linarith)]
      · obtain ⟨p, rfl⟩ : ∃ p : ℝ × ℝ, q = (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2) :=
          ⟨(glLength (d.a' x) - q.1, glTwist (d.a' x) - q.2), Prod.ext (sub_sub_cancel _ _).symm (sub_sub_cancel _ _).symm⟩
        simp only at hq hq' h h1
        have hp0 : 0 ≤ p.1 := by linarith
        have hp1 : p.1 ≤ S + 1 := by linarith
        rw [GU _ p hp1, ← hw.glued hz p (by linarith) (by linarith), hw.collarY p hp0 hp1]
        rcases le_total p.1 S with h2 | h2
        · rw [nodeY, nodeY, (vL p hp0 h2).2]
        · have e1 := (hw.neck hz (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2) (by simp only; linarith) (by simp only; linarith)).trans
            (E (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2) (by simp only; linarith) (by simp only; linarith)).symm
          rw [hβ'.zero_of_ge (by simp only; linarith), hβ'.one_of_le _ (by simp only; linarith), one_smul, zero_smul, zero_add,
            ← hw.glued hz p (by linarith) (by linarith), hw.collarY p hp0 hp1, nodeY] at e1
          simp only [sub_sub_cancel] at e1
          rw [nodeY, nodeY, (vM p h2).2 (add_left_cancel e1)]
    rw [L]
    refine ⟨⟨⟨fun _ p h1 h2 => GM p h1 h2, fun _ p _ _ => R p, fun h => absurd h hz, fun h => absurd h hz⟩, fun p h1 h2 => ?_, fun p h1 h2 => ?_⟩,
      fun vx vy hw p hp hp' => ⟨uniq vx vy hw p hp (hp' hz), ?_⟩⟩
    · rw [GLo _ p (by linarith), nodeX, nodeX, (vL p h1 h2).1]
    · rw [R, GU _ p (by linarith), nodeY, nodeY, (vL p h1 h2).2]
    · have hp2 := hp' hz
      rcases hp.eq_or_lt with h | h
      · have h3 : p.1 ≤ S := by linarith
        rw [R, GU _ p (by linarith), hw.collarY p hp (by linarith), nodeY, nodeY, (vL p hp h3).2]
      · rw [R, hw.glued hz p h hp2]
        exact uniq vx vy hw _ (by simp only; linarith) (by simp only; linarith)

include hβ hβ' in
/-- **The transition at a node, for the new map itself** (12.1, Step 3; the collars from the core).  Let the data be sc-smooth near `x₀`, `a(x₀) = 0`, and all
`δ_m < 2π`.  Let `v^x(x)`, `v^y(x)` be functions on the closed disks which are the new map `(-σ) ∗ (u ∘ φ⁻¹)` for `s̃ ≥ T₀`, and which are sc-smooth near `x₀` and
every `z ≠ 0`, `|z| ≤ 1`.  Then there are sc-smooth `a'`, `b'`, `h'` near `x₀` such that the new map is the element with the coordinates `(a', b', h')`. -/
theorem exists_nodeTransition (hδ : ∀ m, δ m < 2 * Real.pi) (hd : d.SmoothAt O x₀) {vx vy : X 0 → ℂ → Tgt N} (T₀ : ℝ)
    (hv : ∀ x ∈ O, d.IsNewMap β T₀ x (fun p => vx x (expPolar p)) fun p => vy x (expPolar p)) (hx : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ScAt δ h0 hmono vx x₀ z)
    (hy : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ScAt δ h0 hmono vy x₀ z) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ IsScSmooth (F := ScBanach.const ℂ) O₁ d.a' ∧ IsScSmooth (F := ScBanach.const (Tgt N)) O₁ d.b' ∧
      (∀ x ∈ O₁, gluingConst (d.a x) = gluingConst (d.a' x) * Complex.exp (d.Ax (d.θ x) + d.Ay (d.θ x)) ∧ (d.a' x = 0 ↔ d.a x = 0) ∧ ‖d.a' x‖ < stepRad 3) ∧
      ∃ h' : X 0 → (orbitSc N δ h0 hmono) 0, IsScSmooth O₁ h' ∧ ∀ x ∈ O₁, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (d.a' x ≠ 0 → p.1 < glLength (d.a' x)) →
        vx x (expPolar p) = nodeLow β' (d.a' x) (d.b' x) (h' x) p ∧ vy x (expPolar p) = nodeUp β' (d.a' x) (d.b' x) (h' x) p := by
  obtain ⟨T₁, hT₁, key⟩ := exists_nodeLift d hβ hβ' hδ hd
  set S : ℝ := max T₀ T₁ with hS
  have hS0 : 0 ≤ S + 1 := by have := le_max_right T₀ T₁; linarith
  obtain ⟨O₁, hO₁, hx₁, hs₁, ha', hb', hrel, hg⟩ := key S (le_max_right _ _)
  have hne : ∀ z : ℂ, Real.exp (-2 * Real.pi * (S + 1)) ≤ ‖z‖ → z ≠ 0 := fun z h1 h => by
    rw [h, norm_zero] at h1; exact absurd h1 (not_le.2 (Real.exp_pos _))
  have hQ : ContDiff ℝ ∞ fun y : Tgt N × (ℝ × ℝ) => y.1 := contDiff_fst
  obtain ⟨O₃, hO₃, hx₃, hs₃, g, hgs, hgv⟩ := exists_collarData hS0 (fun z h1 h2 => hx z (hne z h1) h2) (fun z h1 h2 => hy z (hne z h1) h2) hO₁ hx₁ hb' hQ hQ
    (fun _ _ _ => rfl) fun _ _ _ => rfl
  have hd₃ := isScDomain_open (X := X) hO₃
  obtain ⟨h', hh', hh'v⟩ := hg O₃ hs₃ hO₃ g hgs
  have R₃ : ∀ {F : ScBanach} {f : X 0 → F 0}, IsScSmooth O₁ f → IsScSmooth O₃ f := fun h => IsScSmooth.of_subset hd₃ hs₃ h
  refine ⟨O₃, hO₃, hx₃, hs₃.trans hs₁, R₃ ha', R₃ hb', fun x hx => hrel x (hs₃ hx), h', hh', fun x hx p hp hp' => ?_⟩
  exact (hh'v x hx).2 (fun p => vx x (expPolar p)) (fun p => vy x (expPolar p)) ⟨(hv x (hs₁ (hs₃ hx))).mono (le_max_left _ _),
    fun p h1 h2 => (hgv x hx p h1 h2).1, fun p h1 h2 => (hgv x hx p h1 h2).2⟩ p hp hp'

end Node

/-! ## 4. The transition at a node, for a family of isomorphisms -/

section Iso

open GWMemoir.General.SmallDiskStructure

variable {m n N : ℕ} {F' : NodalSurface n} {F : NodalSurface m} {𝒟 : SmallDiskStructure F} {𝒟' : SmallDiskStructure F'}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The map `w` on the glued surface `S_c` is, on the two disks at the node, the element with the coordinates `(a, b, h)`. -/
def IsNodeRead (β : ℝ → ℝ) {c : PlumbingPar F} (x : nodalPts F) (a : ℂ) (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0) (w : 𝒟.Glued c → Tgt N) : Prop :=
  ∀ p : ℝ × ℝ, 0 ≤ p.1 → (a ≠ 0 → p.1 < glLength a) →
    w (𝒟.proj c (𝒟.pt x (expPolar p))) = nodeLow β a b h p ∧ w (𝒟.proj c (𝒟.pt (partner x) (expPolar p))) = nodeUp β a b h p

variable {T : Type*} [TopologicalSpace T] {O : Set (X 0)} {ξ₀ : X 0} {x' : nodalPts F'} {x : nodalPts F} {θ : T → W} {c' : T → PlumbingPar F'}
  {c : T → PlumbingPar F} {ψ : ∀ t, 𝒟'.Glued (c' t) → 𝒟.Glued (c t)} {τ : X 0 → T}

/-- **The data at a node for a family of isomorphisms** `ψ_t : S'_{c'(t)} → S_{c(t)}` (4.4 and 12.1, Step 3).  For sc-smooth `a`, `b`, `h`, `θ₀`, `σ`, `a(ξ₀) = 0`, there
are data `d` with these functions, sc-smooth near `ξ₀`, such that near `ξ₀` the new plumbing parameter is `c'_{x'} = c(a')`, and such that for every map `w` on
`S_c` with the coordinates `(a, b, h)` on the disks the map `(-σ) ∗ (w ∘ ψ)` is the new map in the sense of `IsNewMap`. -/
theorem NeckFamily.exists_nodeData {θ₀ : X 0 → W} {a : X 0 → ℂ} (H : NeckFamily θ₀ a univ O ξ₀ 𝒟' 𝒟 x' x θ c' c ψ τ) (hO : IsOpen O) (hξ₀ : ξ₀ ∈ O)
    {b : X 0 → Tgt N} {h : X 0 → (orbitSc N δ h0 hmono) 0} {σ : X 0 → ℝ} (ha : IsScSmooth (F := ScBanach.const ℂ) O a)
    (hb : IsScSmooth (F := ScBanach.const (Tgt N)) O b) (hh : IsScSmooth O h) (hθ : IsScSmooth (F := ScBanach.const W) O θ₀)
    (hσ : IsScSmooth (F := ScBanach.const ℝ) O σ) (ha0 : a ξ₀ = 0) (β : ℝ → ℝ) :
    ∃ d : NodeData N δ h0 hmono X W, d.a = a ∧ d.b = b ∧ d.h = h ∧ d.θ = θ₀ ∧ d.σ = σ ∧ d.SmoothAt O ξ₀ ∧
      ∃ (T₀ : ℝ) (O₁ : Set (X 0)), IsOpen O₁ ∧ ξ₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∀ ξ ∈ O₁, (c' (τ ξ)).at' x' = gluingConst (d.a' ξ) ∧
        ∀ w : 𝒟.Glued (c (τ ξ)) → Tgt N, IsNodeRead β x (d.a ξ) (d.b ξ) (d.h ξ) w →
          d.IsNewMap β T₀ ξ (fun p => tShift (-σ ξ) (w (ψ (τ ξ) (𝒟'.proj _ (𝒟'.pt x' (expPolar p))))))
            fun p => tShift (-σ ξ) (w (ψ (τ ξ) (𝒟'.proj _ (𝒟'.pt (partner x') (expPolar p))))) := by
  obtain ⟨Ax, Ay, U, ρ, hρ, hρ1, hAx, hAy, hU, hU0, hN⟩ := exists_isNeckForm H.neck H.neck_partner H.cont H.cont' H.dense
  have eθ : θ₀ ξ₀ = θ (τ ξ₀) := H.eq_θ ξ₀ hξ₀
  let d : NodeData N δ h0 hmono X W := ⟨a, b, h, θ₀, σ, Ax, Ay, U⟩
  have hd : d.SmoothAt O ξ₀ := ⟨hO, hξ₀, ha, hb, hh, hθ, hσ, by rw [show d.θ ξ₀ = _ from eθ]; exact hAx,
    by rw [show d.θ ξ₀ = _ from eθ]; exact hAy, by rw [show d.θ ξ₀ = _ from eθ]; exact hU, Eventually.of_forall hU0, ha0⟩
  have hpi := Real.pi_pos
  have lim : Tendsto (fun S : ℝ => Real.exp (-2 * Real.pi * S)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  obtain ⟨T₀, hT₀⟩ := (lim.eventually (gt_mem_nhds hρ)).exists
  obtain ⟨O₁, hO₁s, hO₁, hξ₁⟩ := _root_.mem_nhds_iff.1 ((hO.eventually_mem hξ₀).and (H.cont_τ.eventually hN))
  refine ⟨d, rfl, rfl, rfl, rfl, rfl, hd, T₀, O₁, hO₁, hξ₁, fun ξ hξ => (hO₁s hξ).1, fun ξ hξ => ?_⟩
  obtain ⟨f0, f1⟩ := hO₁s hξ
  have hF : IsNeckForm 𝒟' 𝒟 (ψ (τ ξ)) x' x (d.Ax (d.θ ξ)) (d.Ay (d.θ ξ)) (fun q => d.U (d.θ ξ, q)) ρ := by
    rw [show d.θ ξ = θ (τ ξ) from H.eq_θ ξ f0]; exact f1
  have hc : (c (τ ξ)).at' x = gluingConst (d.a ξ) := H.par ξ f0 (mem_univ _)
  -- the new gluing parameter
  have e1 : gluingConst (d.a ξ) * d.fac ξ = (c' (τ ξ)).at' x' := by
    rw [← hc, hF.par, NodeData.fac, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hcc : (c' (τ ξ)).at' x' = gluingConst (d.a' ξ) := by
    rw [← e1]
    exact (gluingConst_mulPar (a := d.a ξ) (u := d.fac ξ) (Complex.exp_ne_zero _) (by rw [e1]; exact (c' (τ ξ)).norm_lt x')).symm
  have hrel : gluingConst (d.a ξ) = gluingConst (d.a' ξ) * Complex.exp (d.Ax (d.θ ξ) + d.Ay (d.θ ξ)) := by rw [← hc, hF.par, hcc]
  refine ⟨hcc, fun w hw => ?_⟩
  have hexp : ∀ p : ℝ × ℝ, T₀ ≤ p.1 → ‖expPolar p‖ < ρ := fun p hp => by
    rw [General.norm_expPolar']; exact (Real.exp_le_exp.2 (by nlinarith)).trans_lt hT₀
  -- the image of a point lies on the neck of the old surface
  have pos : ∀ (z : nodalPts F) (q : ℝ × ℝ), (c (τ ξ)).at' z = gluingConst (d.a ξ) → ‖expPolar q‖ < 1 → 𝒟.pt z (expPolar q) ∈ 𝒟.dom (c (τ ξ)) →
      0 ≤ q.1 ∧ (d.a ξ ≠ 0 → q.1 < glLength (d.a ξ)) := fun z q hz h1 h2 => by
    refine ⟨?_, fun hne => ?_⟩
    · rw [General.norm_expPolar', Real.exp_lt_one_iff] at h1; nlinarith
    · have h3 := (mem_dom_iff (pt_mem_cdisk h1.le h1.le)).1 h2 (by rw [hz]; exact fun h => hne (gluingConst_eq_zero_iff.1 h))
      rw [hz, chart_pt h1.le, gluingConst_eq hne, General.norm_expPolar', General.norm_expPolar', Real.exp_lt_exp] at h3
      nlinarith
  have hzw : d.a' ξ = 0 ↔ d.a ξ = 0 :=
    ⟨fun h => gluingConst_eq_zero_iff.1 (by rw [hrel, h, gluingConst_zero, zero_mul]), fun h => by rw [NodeData.a', h, mulPar_zero_left]⟩
  have fx : ∀ p : ℝ × ℝ, T₀ ≤ p.1 → (d.a' ξ ≠ 0 → p.1 ≤ glLength (d.a' ξ) - T₀) →
      w (ψ (τ ξ) (𝒟'.proj _ (𝒟'.pt x' (expPolar p)))) = nodeLow β (d.a ξ) (d.b ξ) (d.h ξ) (d.φx ξ (d.a' ξ) p) := fun p hp hp' => by
    obtain ⟨-, b2, b3, b4⟩ := hF.left (expPolar p) (hexp p hp) fun h' => by
      have hne : d.a' ξ ≠ 0 := fun h => h' (by rw [hcc, h, gluingConst_zero])
      rw [hcc, div_lt_comm₀ hρ (norm_pos_iff.2 (expPolar_ne_zero' p)), gluingConst_eq hne, General.norm_expPolar', General.norm_expPolar', ← Real.exp_sub]
      exact (Real.exp_le_exp.2 (by have := hp' hne; simp only; nlinarith)).trans_lt hT₀
    rw [hcc, ← expPolar_endMap] at b2 b3 b4
    obtain ⟨g1, g2⟩ := pos x _ hc b2 b3
    rw [b4]
    exact (hw _ g1 g2).1
  have fy : d.a' ξ = 0 → ∀ p : ℝ × ℝ, T₀ ≤ p.1 →
      w (ψ (τ ξ) (𝒟'.proj _ (𝒟'.pt (partner x') (expPolar p)))) = nodeUp β (d.a ξ) (d.b ξ) (d.h ξ) (d.φy ξ 0 p) := fun hz p hp => by
    have c0 : (c' (τ ξ)).at' x' = gluingConst 0 := by rw [hcc, hz]
    obtain ⟨-, b2, b3, b4⟩ := hF.right (expPolar p) (hexp p hp) fun h' => absurd (c0.trans gluingConst_zero) h'
    have e : expPolar (d.φy ξ 0 p) = expPolar p * Complex.exp (d.Ay (d.θ ξ) - d.U (d.θ ξ, (gluingConst 0 / expPolar p, expPolar p))) := by
      rw [NodeData.φy, expPolar_endMap, revU, ← sub_eq_add_neg]
    rw [c0, ← e] at b2 b3 b4
    obtain ⟨g1, g2⟩ := pos (partner x) _ ((PlumbingPar.at_partner _ x).trans hc) b2 b3
    rw [b4]
    exact (hw _ g1 g2).2
  refine ⟨fun hz p h1 h2 => ?_, fun hz p h1 h2 => ?_, fun hz p h1 => ?_, fun hz p h1 => ?_⟩
  · rw [fx p h1 fun _ => h2, nodeLow, if_neg fun h => hz (hzw.2 h)]
  · have hz1 : ‖expPolar (glLength (d.a' ξ) - p.1, glTwist (d.a' ξ) - p.2)‖ < 1 := by
      rw [General.norm_expPolar', Real.exp_lt_one_iff]; nlinarith
    have e2 : expPolar (glLength (d.a' ξ) - p.1, glTwist (d.a' ξ) - p.2) = gluingConst (d.a' ξ) / expPolar p := by
      rw [gluingConst_eq hz]; exact expPolar_sub (glLength (d.a' ξ), glTwist (d.a' ξ)) p
    have hcne : gluingConst (d.a' ξ) ≠ 0 := fun h => hz (gluingConst_eq_zero_iff.1 h)
    obtain ⟨-, e3⟩ := proj_pt_partner (𝒟 := 𝒟') (c := c' (τ ξ)) (x := x') (z := expPolar (glLength (d.a' ξ) - p.1, glTwist (d.a' ξ) - p.2))
      (by rw [hcc]; exact hcne) hz1 (by
        rw [hcc, gluingConst_eq hz, General.norm_expPolar', General.norm_expPolar', Real.exp_lt_exp]; simp only; nlinarith)
    rw [e3, hcc, e2, div_div_cancel₀ hcne]
  · rw [fx p h1 fun h => absurd hz h, nodeLow, if_pos (hzw.1 hz), hz]
  · rw [fy hz p h1, nodeUp, if_pos (hzw.1 hz)]

end Iso

/-! ## 5. An example -/

section Example

variable (N : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma valP_zero_sc (p : HalfP) : valP (0 : (orbitSc N δ h0 hmono) 0) p = 0 := by
  have h := valP_add_sc (0 : (orbitSc N δ h0 hmono) 0) 0 p
  rw [add_zero] at h
  exact left_eq_add.1 h

lemma valN_zero_sc (p : HalfN) : valN (0 : (orbitSc N δ h0 hmono) 0) p = 0 := by
  have h := valN_add_sc (0 : (orbitSc N δ h0 hmono) 0) 0 p
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- **Example** for the hypotheses of `exists_nodeTransition`: the parameters `(a, b) ∈ ℂ × (ℝ × ℝᴺ)`, constant maps `u = b`, `σ = θ = b₁`, `A^x(w) = w`, `A^y(w) = i w`,
`U(w, Z, ζ) = w (Z + ζ + Zζ)`. -/
theorem exists_node_example {β : ℝ → ℝ} (hβ : IsCutoff β) : ∃ (d : NodeData N δ h0 hmono (ScBanach.const (ℂ × Tgt N)) ℝ)
    (vx vy : (ScBanach.const (ℂ × Tgt N)) 0 → ℂ → Tgt N), d.SmoothAt univ (0 : ℂ × Tgt N) ∧ (∀ x : ℂ × Tgt N, d.a x = x.1 ∧ d.b x = x.2 ∧ d.σ x = x.2.1 ∧ d.θ x = x.2.1 ∧
        ∀ w Z ζ, d.Ax w = w ∧ d.Ay w = Complex.I * w ∧ d.U (w, (Z, ζ)) = w * (Z + ζ + Z * ζ)) ∧
      (∀ x, d.IsNewMap β 0 x (fun p => vx x (expPolar p)) fun p => vy x (expPolar p)) ∧
      ∀ z, ScAt δ h0 hmono vx (0 : ℂ × Tgt N) z ∧ ScAt δ h0 hmono vy (0 : ℂ × Tgt N) z := by
  set X₁ := ScBanach.const (ℂ × Tgt N) with hX₁
  have hu := isScDomain_univ X₁
  have h1 : IsScSmooth (F := ScBanach.const (ℂ × Tgt N)) univ fun q : X₁ 0 => q :=
    (ScOperator.id (ScBanach.const (ℂ × Tgt N))).isScSmooth hu
  have hc : ∀ {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P'] {k : ℂ × Tgt N → P'}, ContDiff ℝ ∞ k →
      IsScSmooth (F := ScBanach.const P') univ fun q : X₁ 0 => k q := fun hk => isScSmooth_contDiff_comp hu h1 hk
  let d : NodeData N δ h0 hmono X₁ ℝ := ⟨fun q => q.1, fun q => q.2, fun _ => 0, fun q => q.2.1, fun q => q.2.1, fun w => w, fun w => Complex.I * w,
    fun y => y.1 * (y.2.1 + y.2.2 + y.2.1 * y.2.2)⟩
  have hv : ContDiff ℝ ∞ fun y : (ℂ × Tgt N) × ℂ => tShift (-y.1.2.1) y.1.2 := by unfold tShift; fun_prop
  have hs : ∀ z, ScAt δ h0 hmono (fun (x : X₁ 0) (_ : ℂ) => tShift (-x.2.1) x.2) (0 : ℂ × Tgt N) z := fun z =>
    scAt_const isOpen_univ (mem_univ _) h1 (Φ := fun y : (ℂ × Tgt N) × ℂ => tShift (-y.1.2.1) y.1.2) (Eventually.of_forall fun y => hv.contDiffAt)
  have eX : ∀ (b : Tgt N) p, nodeX b (0 : (orbitSc N δ h0 hmono) 0) p = b := fun b p => by rw [nodeX, valP_zero_sc, add_zero]
  have eY : ∀ (b : Tgt N) p, nodeY b (0 : (orbitSc N δ h0 hmono) 0) p = b := fun b p => by rw [nodeY, valN_zero_sc, add_zero]
  have eZ : ∀ a (b : Tgt N) p, nodeZ β a b (0 : (orbitSc N δ h0 hmono) 0) p = b := fun a b p => by
    rw [nodeZ_eq hβ, valP_zero_sc, valN_zero_sc, smul_zero, smul_zero, add_zero, add_zero]
  refine ⟨d, fun x _ => tShift (-x.2.1) x.2, fun x _ => tShift (-x.2.1) x.2, ⟨isOpen_univ, mem_univ _, hc contDiff_fst, hc contDiff_snd,
    (Polyfold.ScOperator.zeroOp _ _).isScSmooth hu, hc (contDiff_fst.comp contDiff_snd), hc (contDiff_fst.comp contDiff_snd),
    Eventually.of_forall fun w => Complex.ofRealCLM.contDiff.contDiffAt, Eventually.of_forall fun w => (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffAt,
    Eventually.of_forall fun w => ?_, Eventually.of_forall fun w => by simp [d], rfl⟩, fun x => ⟨rfl, rfl, rfl, rfl, fun w Z ζ => ⟨rfl, rfl, rfl⟩⟩, fun x => ⟨fun _ p _ _ => ?_,
      fun _ p _ _ => rfl, fun _ p _ => ?_, fun _ p _ => ?_⟩, fun z => ⟨hs z, hs z⟩⟩
  · exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (by fun_prop : ContDiff ℝ ∞ fun y : ℝ × (ℂ × ℂ) => y.2.1 + y.2.2 + y.2.1 * y.2.2)).contDiffAt
  · exact (congrArg (tShift (-x.2.1)) (eZ _ _ _)).symm
  · exact (congrArg (tShift (-x.2.1)) (eX _ _)).symm
  · exact (congrArg (tShift (-x.2.1)) (eY _ _)).symm

end Example

end SFT
