import GWMemoir.P1NN13

/-!
# Two ghost-bubble charts of one stratum: the reading relation on the far neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over `a = 0` the new section of the transition is
`η'(y) = ex_{u₀ y}⁻¹(g(ex_{u₀(D y)} η(D y)))` (`GWMemoir.p1nn_tau_zero_spec`, with
`g = M_{c'}⁻¹ ∘ M_c`).  Where the points `u₀ y`, `u₀(D y)` lie in the disc `|φ| < 1` of the chart
`φ` of `S²` at `e₂`, the local addition `p1NLoc` is affine in `φ` (`GWMemoir.p1NLoc_chart`), and
this formula reads

  `Γ η'(y) = φ(g(φ⁻¹(φ(u₀(D y)) + Γ η(D y)))) − φ(u₀ y)`

(**`p1nn_read_of_ex`**).  With a smooth `G` equal to `φ ∘ g ∘ φ⁻¹` at the relevant points (for a
Möbius family: `p1mcExt` of `GWMemoir.P1MobComp2`), this is the reading relation `P1NNFarRead` of
`GWMemoir.P1NN13` (**`p1nn_farRead_of`**), which with `GWMemoir.p1nn_far_rep` identifies the far
neck map with the neck block of `η'`.

## Main results

* `p1nn_mem_img`: a point of the chart at `e₂` lies in the image of `ex_x` when `x` has centre `e₂`;
* **`p1nn_read_of_ex`**: the reading of `ex_x⁻¹(g(ex_{x'} v))` in the chart at `e₂`;
* **`p1nn_farRead_of`**: the reading relation from the formula of the transition;
* `p1nn_farRead_of_witness`: its hypotheses hold for `g = id`, `G(w, x) = x`, `D = id`, `η = 0`,
  `η' = 0`, on the far neck at `inl e₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold

noncomputable section

namespace GWMemoir

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The reading of `ex_x⁻¹ ∘ g ∘ ex_{x'}` -/

section Read

/-- A point of the sphere is `−e₂` when `1 + ⟪e₂, y⟫ = 0`. -/
lemma p1nn_eq_neg_of_inner {y : S2} (h : 1 + inner ℝ ((pt 2 : S2) : E3) (y : E3) = 0) :
    y = -pt 2 := by
  have hy : ‖(y : E3)‖ = 1 := norm_eq_of_mem_sphere y
  have he : ‖((pt 2 : S2) : E3)‖ = 1 := norm_eq_of_mem_sphere _
  have h0 : ‖(y : E3) + ((pt 2 : S2) : E3)‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, hy, he, real_inner_comm]
    linarith
  have h1 : (y : E3) + ((pt 2 : S2) : E3) = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    exact norm_eq_zero.1 this
  apply Subtype.ext
  change (y : E3) = -((pt 2 : S2) : E3)
  exact eq_neg_of_add_eq_zero_left h1

/-- **A point of the chart at `e₂` lies in the image of `ex_x`** when the centre of `x` is
`e₂`. -/
lemma p1nn_mem_img {x y : S2} (hc : p1lCen x = ((pt 2 : S2) : E3)) (hy : y ∈ (φ₂).source) :
    y ∈ p1NLocImg x := by
  change 1 + inner ℝ (p1lCen x) (y : E3) ≠ 0
  rw [hc]
  intro h
  have hne := p1nn_eq_neg_of_inner h
  rw [extChartAt_source] at hy
  change y ∈ (stereographic' 2 (-(pt 2 : S2))).source at hy
  rw [stereographic'_source] at hy
  exact hy hne

/-- **The reading of `ex_x⁻¹(g(ex_{x'} v))` in the chart at `e₂`**: for `x`, `x'` in the disc
`|φ| < 1` and `z = g(ex_{x'} v)` in the chart,
`Γ_{x → e₂} ex_x⁻¹ z = φ(g(φ⁻¹(φ x' + Γ_{x' → e₂} v))) − φ x`. -/
theorem p1nn_read_of_ex {x x' : S2} (hx : x ∈ (φ₂).source) (hx1 : ‖φ₂ x‖ < 1)
    (hx' : x' ∈ (φ₂).source) (hx1' : ‖φ₂ x'‖ < 1) {gf : S2 → S2} {v : E2}
    (hz : gf (p1NLoc.ex ⟨x', v⟩) ∈ (φ₂).source) :
    tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x (p1NLocInv x (gf (p1NLoc.ex ⟨x', v⟩))) =
      φ₂ (gf ((φ₂).symm (φ₂ x' + tangentCoordChange 𝓘(ℝ, E2) x' (pt 2 : S2) x' v))) - φ₂ x := by
  have hc := p1lCen_of_chart_lt hx hx1
  have hc' := p1lCen_of_chart_lt hx' hx1'
  have hex' := p1NLoc_chart hx' hc' v
  set z := gf (p1NLoc.ex ⟨x', v⟩) with hzdef
  have hinv := p1NLoc_ex_inv (p1nn_mem_img hc hz)
  rw [p1NLoc_chart hx hc] at hinv
  have h2 := congrArg φ₂ hinv
  rw [(φ₂).right_inv (s2_mem_target _ _)] at h2
  rw [← hex']
  rw [← h2]
  abel

end Read

/-! ## 2. The reading relation on the far neck -/

section Far

variable {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} {w : Fin d → ℝ} {gf : S2 → S2}
  {Dm : S22 → S22} {η η' : Section E2 twoSpheres}

/-- The conditions of the reading at a point `y` of the neck: `u₀ y`, `u₀(D y)` in the disc
`|φ| < 1`, `g(ex_{u₀(D y)} η(D y))` in the chart at `e₂`, and `G = φ ∘ g ∘ φ⁻¹` at
`φ(u₀(D y)) + Γ η(D y)`. -/
def P1NNReadAt (G : (Fin d → ℝ) × E2 → E2) (w : Fin d → ℝ) (gf : S2 → S2) (Dm : S22 → S22)
    (η : Section E2 twoSpheres) (y : S22) : Prop :=
  p1NFold y ∈ (φ₂).source ∧ ‖φ₂ (p1NFold y)‖ < 1 ∧
    p1NFold (Dm y) ∈ (φ₂).source ∧ ‖φ₂ (p1NFold (Dm y))‖ < 1 ∧
    gf (p1NLoc.ex ⟨p1NFold (Dm y), η (Dm y)⟩) ∈ (φ₂).source ∧
    G (w, φ₂ (p1NFold (Dm y)) + p1nnGm (Dm y) (η (Dm y))) =
      φ₂ (gf ((φ₂).symm (φ₂ (p1NFold (Dm y)) + p1nnGm (Dm y) (η (Dm y)))))

/-- **The reading relation from the formula of the transition**: if
`η'(y) = ex_{u₀ y}⁻¹(g(ex_{u₀(D y)} η(D y)))` on the far neck and at the node, `D(node) = node`,
and the conditions `P1NNReadAt` hold at the node and on the far neck, then `P1NNFarRead`. -/
theorem p1nn_farRead_of
    (hT : ∀ y, η' y = p1NLocInv (p1NFold y) (gf (p1NLoc.ex ⟨p1NFold (Dm y), η (Dm y)⟩)))
    (hfar : ∀ x : ℝ × ℝ, 3 / 2 ≤ x.1 →
      P1NNReadAt G w gf Dm η (twoSpheres.polar holChartInl (x.1 + 1, x.2)))
    (hnode : Dm (Sum.inl (pt 2)) = Sum.inl (pt 2))
    (hread : P1NNReadAt G w gf Dm η (Sum.inl (pt 2))) :
    P1NNFarRead G w Dm η η' := by
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfar x hx
    rw [hT, h6]
    exact p1nn_read_of_ex h1 h2 h3 h4 h5
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hread
    have hr := p1nn_read_of_ex h1 h2 h3 h4 h5
    have hs : (pt 2 : S2) ∈ (φ₂).source := mem_extChartAt_source _
    have hF : p1NFold (Sum.inl (pt 2) : S22) = pt 2 := rfl
    rw [hT (Sum.inl (pt 2))]
    simp only [p1nnGm, hnode, hF, tangentCoordChange_self hs, gwIso_extChartAt_self, zero_add,
      sub_zero] at hr h6 ⊢
    rw [hr, h6]

/-- **Witness**: for `g = id`, `G(w, x) = x`, `D = id`, `η = η' = 0`, the hypotheses of
`p1nn_farRead_of` hold (the far neck at `inl e₂` lies in `|φ| < 1`). -/
theorem p1nn_farRead_of_witness :
    (∀ y, (0 : Section E2 twoSpheres) y = p1NLocInv (p1NFold y)
      (id (p1NLoc.ex ⟨p1NFold (id y), (0 : Section E2 twoSpheres) (id y)⟩))) ∧
    (∀ x : ℝ × ℝ, 3 / 2 ≤ x.1 →
      P1NNReadAt (fun q : (Fin 0 → ℝ) × E2 => q.2) 0 id id 0
        (twoSpheres.polar holChartInl (x.1 + 1, x.2))) ∧
    id (Sum.inl (pt 2) : S22) = Sum.inl (pt 2) ∧
    P1NNReadAt (fun q : (Fin 0 → ℝ) × E2 => q.2) 0 id id 0 (Sum.inl (pt 2)) := by
  have hz : ∀ q : S2, p1NLocInv q (p1NLoc.ex ⟨q, 0⟩) = 0 := fun q => p1NLocInv_ex q 0
  have hpt : ∀ x : ℝ × ℝ, 3 / 2 ≤ x.1 →
      p1NFold (twoSpheres.polar holChartInl (x.1 + 1, x.2)) ∈ (φ₂).source ∧
        ‖φ₂ (p1NFold (twoSpheres.polar holChartInl (x.1 + 1, x.2)))‖ < 1 := fun x hx => by
    rw [p1nn_polar_inl]
    refine ⟨p1ns_mem_source (nodeSa_chi_symm_ne _), ?_⟩
    change ‖φ₂ (nodeU_chart.symm (expPolar (x.1 + 1, x.2)))‖ < 1
    rw [p1np_norm_phi_symm]
    have hn : ‖expPolar (x.1 + 1, x.2)‖ = Real.exp (-2 * Real.pi * (x.1 + 1)) := by
      rw [← p1nn_E_expPolar, p1nn_norm_E]; simp
    rw [hn]
    have hpi := Real.pi_gt_three
    have h1 : Real.exp (-2 * Real.pi * (x.1 + 1)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (-1) < 1 / 2 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  have hex0 : ∀ q : S2, p1NLoc.ex ⟨q, (0 : E2)⟩ = q := fun q => p1NLoc.ex_zero q
  refine ⟨fun y => (hz _).symm, fun x hx => ?_, rfl, ?_⟩
  · obtain ⟨h1, h2⟩ := hpt x hx
    refine ⟨h1, h2, h1, h2, ?_, ?_⟩
    · change p1NLoc.ex ⟨_, (0 : E2)⟩ ∈ (φ₂).source
      rw [hex0]; exact h1
    · change _ = φ₂ ((φ₂).symm _)
      rw [(φ₂).right_inv (s2_mem_target _ _)]
  · have hs : (pt 2 : S2) ∈ (φ₂).source := mem_extChartAt_source _
    have h0 : ‖φ₂ (pt 2 : S2)‖ < 1 := by rw [gwIso_extChartAt_self, norm_zero]; exact one_pos
    refine ⟨hs, h0, hs, h0, ?_, ?_⟩
    · change p1NLoc.ex ⟨_, (0 : E2)⟩ ∈ (φ₂).source
      rw [hex0]; exact hs
    · change _ = φ₂ ((φ₂).symm _)
      rw [(φ₂).right_inv (s2_mem_target _ _)]

end Far

end GWMemoir
