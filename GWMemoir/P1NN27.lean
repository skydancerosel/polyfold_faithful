import GWMemoir.P1NN26

/-!
# Two ghost-bubble charts of one stratum: the new section on the ghost sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and
Lemmas 3.14–3.17 (the transitions between charts of the same type), for the ghost-bubble charts
of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On the ghost sphere the centre `u₀` is the constant `e₂` and the domain map of the transition
over `a = 0` is the identity, so the new section is `η'(inr y) = ex_{e₂}⁻¹(g(ex_{e₂} η(inr y)))`.
The local addition at `e₂` is affine in the chart `φ` at `e₂` (`GWMemoir.p1NLoc_chart`), so for
small sections

  `η'(inr y) = G(w, η(inr y))`,   `G = p1nnGExt g` the extension of `φ ∘ g ∘ φ⁻¹`

at every point of the ghost sphere (**`p1nn_ghost_read_small`**).  This rests on a sup bound of
`η_x` on the whole ghost sphere (**`p1nn_eta_ghost_bound`**): the disc cores, the necks
`s ≥ s₀ + 1` and the nodal points cover the surface, and on the ghost sphere the readings of
`p1NAtlas` are the vectors themselves.

The rest `ζ' = p1nnRest χ η'` of `GWMemoir.P1NN24` is then split as

  `ζ' = p1nnRestN χ η' + p1nnGF χ η'`,
  `p1nnRestN χ η = (1 − χ) Γ η(inl ·) ⊔ (1 − χ) η(inr ·)`,  `p1nnGF χ η = 0 ⊔ χ η(inr ·)`

(**`p1nn_rest_split`**): the first part lives near the node on both spheres and is read off from
the two neck blocks at `inl e₂` and `inr e₂`; the second lives on the ghost sphere away from the
node.  Sections that agree on one sphere have the same disc and neck blocks centred there
(`p1nn_discRep_congr_side`, `p1nn_neck_congr_side`), so the blocks of `p1nnRestN` on the main
sphere are those of the rest (**`p1nn_restN_neck_inl`**, **`p1nn_restN_disc_inl`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The sup bound on the ghost sphere -/

section Bound

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

lemma p1nn_pt2_src : (pt 2 : S2) ∈ (φ₂).source := mem_extChartAt_source _

include hA in
/-- **The sup bound of `η_x` on the ghost sphere**: `‖η_x(inr y)‖ ≤ K ‖x‖` for all `y`. -/
theorem p1nn_eta_ghost_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : (p1NEuSc hA δ h0 hmono hD) 0) (y : S2),
    ‖p1NEta hA δ h0 hmono hD x (Sum.inr y)‖ ≤ K * ‖x‖ := by
  obtain ⟨K, hK, hb⟩ := p1NEta_bound hA δ h0 hmono hD
  refine ⟨2 * K, by positivity, fun x y => ?_⟩
  obtain ⟨hdisc, hneck⟩ := hb x
  have hKx : 0 ≤ K * ‖x‖ := mul_nonneg hK (norm_nonneg x)
  set η := p1NEta hA δ h0 hmono hD x with hη
  rcases A.cover (Sum.inr y) with ⟨i, p, hp, hy⟩ | ⟨j, hy | ⟨p, hp, hy⟩⟩
  · obtain ⟨-, h2, -⟩ := hdisc i p hp
    have e : p1nzRd p1NFold (A.center i) η (twoSpheres.place (A.center i) (A.ε i) p) =
        η (Sum.inr y) := by
      change tangentCoordChange 𝓘(ℝ, E2) (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
        (p1NFold (A.center i)) (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
        (η (twoSpheres.discPt (A.center i) (A.ε i) p)) = _
      rw [← hy]
      obtain ⟨b, z, hz⟩ := t4kk_exists_side (A.center i)
      cases b
      · rw [hz]; exact tangentCoordChange_self p1nn_pt2_src
      · exfalso
        rw [hz, t4kk_discPt_side] at hy
        exact Sum.inr_ne_inl hy
    rw [e] at h2
    linarith
  · obtain ⟨h1, -⟩ := hneck j
    rw [hy]
    linarith
  · obtain ⟨h1, h2⟩ := hneck j
    have h3 := h2 p hp
    rw [← hy] at h3
    have e : secAt p1NFold (A.node j) η (Sum.inr y) = η (Sum.inr y) := by
      change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold (A.node j)) (pt 2 : S2) _ = _
      rw [p1NFold_node]
      exact tangentCoordChange_self p1nn_pt2_src
    rw [e] at h3
    have h4 := norm_le_insert' (η (Sum.inr y)) (η (A.node j))
    linarith

end Bound

/-! ## 2. The new section on the ghost sphere -/

section Read

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The reading on the ghost sphere from a bound**: if `η'(y) = ex_{u₀ y}⁻¹(g(ex_{u₀(D y)}
η(D y)))` at `y = inr y'`, `D` fixes `inr y'` and `‖η(inr y')‖ ≤ 1/2`, then
`η'(inr y') = G(w, η(inr y'))`, `G = p1nnGExt g`. -/
theorem p1nn_ghost_read_of {gf : S2 → S2}
    (hg : ∀ v : E2, ‖v‖ < 1 → gf ((φ₂).symm v) ∈ (φ₂).source) {d : ℕ} (w : Fin d → ℝ)
    {Dm : S22 → S22} {η η' : Section E2 twoSpheres} {y : S2} (hDm : Dm (Sum.inr y) = Sum.inr y)
    (hT : η' (Sum.inr y) = p1NLocInv (p1NFold (Sum.inr y : S22))
      (gf (p1NLoc.ex ⟨p1NFold (Dm (Sum.inr y)), η (Dm (Sum.inr y))⟩)))
    (hb : ‖η (Sum.inr y)‖ ≤ 1 / 2) :
    η' (Sum.inr y) = p1nnGExt gf d (w, η (Sum.inr y)) := by
  have hF : p1NFold (Sum.inr y : S22) = pt 2 := rfl
  have h00 : φ₂ (pt 2 : S2) = 0 := gwIso_extChartAt_self _
  have hGm : p1nnGm (Sum.inr y : S22) (η (Sum.inr y)) = η (Sum.inr y) :=
    tangentCoordChange_self p1nn_pt2_src
  have hR : P1NNReadAt (p1nnGExt gf d) w gf Dm η (Sum.inr y) := by
    refine p1nn_readAt_of hg w (by rw [hF]; exact p1nn_pt2_src)
      (by rw [hF, h00, norm_zero]; exact one_pos) (by rw [hDm, hF]; exact p1nn_pt2_src) ?_
    rw [hDm, hF, h00, norm_zero, zero_add, hGm]
    exact hb
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
  have hr := p1nn_read_of_ex h1 h2 h3 h4 h5
  rw [hDm] at hr h6
  rw [hT, hDm]
  simp only [p1nnGm, hF, tangentCoordChange_self p1nn_pt2_src, h00, zero_add,
    sub_zero] at hr h6 ⊢
  rw [hr, h6]

include hA in
/-- **The new section on the ghost sphere for small sections**: there is `r > 0` such that for
`‖x‖ < r`, `g = M_{c'}⁻¹ ∘ M_c` sending the disc `|φ| < 1` into the domain of `φ`, and `x'`
related to `x` by the formula of the transition with a domain map `D` fixing the ghost sphere,
`η_{x'}(inr y) = G(w, η_x(inr y))` for every `y` (`G = p1nnGExt g`), and `‖η_x(inr y)‖ ≤ 1/2`. -/
theorem p1nn_ghost_read_small :
    ∃ r : ℝ, 0 < r ∧ ∀ (x x' : (p1NEuSc hA δ h0 hmono hD) 0), ‖x‖ < r →
      ∀ {c c' : p1Conf3},
        (∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source) →
        ∀ {Dm : S22 → S22}, (∀ y, Dm (Sum.inr y) = Sum.inr y) →
        (∀ y, p1NEta hA δ h0 hmono hD x' y =
          p1NLocInv (p1NFold y) (p1MobInv c' (p1nnU0 c x (Dm y)))) →
        ∀ (d : ℕ) (w : Fin d → ℝ) (y : S2),
          p1NEta hA δ h0 hmono hD x' (Sum.inr y) =
            p1nnGExt (p1MobInv c' ∘ p1Mob c) d (w, p1NEta hA δ h0 hmono hD x (Sum.inr y)) ∧
          ‖p1NEta hA δ h0 hmono hD x (Sum.inr y)‖ ≤ 1 / 2 := by
  obtain ⟨K, hK, hb⟩ := p1nn_eta_ghost_bound hA δ h0 hmono hD
  refine ⟨1 / (2 * (K + 1)), by positivity, fun x x' hx c c' hg Dm hDm hτ d w y => ?_⟩
  have hx0 := norm_nonneg x
  have hbd : ‖p1NEta hA δ h0 hmono hD x (Sum.inr y)‖ ≤ 1 / 2 := by
    have h1 : K * ‖x‖ ≤ K * (1 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hx.le hK
    have h2 : K * (1 / (2 * (K + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith [hb x y]
  refine ⟨p1nn_ghost_read_of hg w (hDm y) ?_ hbd, hbd⟩
  exact p1nn_far_hT_tau hA δ h0 hmono hD hτ (Sum.inr y)

/-- The domain map `D_q = μ_q ⊔ id` fixes the ghost sphere. -/
lemma p1nnDom_fix_inr (s : Fin 3) {q : S2} (hq0 : q ≠ pt 0) (hq2 : q ≠ pt 2) (y : S2) :
    (p1nnDom s q hq0 hq2).φ (Sum.inr y) = Sum.inr y := rfl

/-- **Witness**: for `c' = c` (`g = id`), `x' = x = 0` and `D = id`, the formula of the
transition holds and `η_0 = 0` on the ghost sphere. -/
theorem p1nn_ghost_read_witness (c : p1Conf3) :
    (∀ v : E2, ‖v‖ < 1 → (p1MobInv c ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source) ∧
      ∀ y : S2, (id (Sum.inr y : S22)) = Sum.inr y :=
  ⟨p1nn_mobG_witness c, fun _ => rfl⟩

end Read

/-! ## 3. The split of the rest -/

section Split

/-- **The rest near the node**: `(1 − χ) Γ_{· → e₂} η(inl ·) ⊔ (1 − χ) η(inr ·)`. -/
def p1nnRestN (χ : S2 → ℝ) (η : Section E2 twoSpheres) : Section E2 twoSpheres :=
  Sum.elim (fun y => (1 - χ y) • tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)))
    (fun y => (1 - χ y) • η (Sum.inr y))

/-- **The far part on the ghost sphere**: `0 ⊔ χ η(inr ·)`. -/
def p1nnGF (χ : S2 → ℝ) (η : Section E2 twoSpheres) : Section E2 twoSpheres :=
  t4kkExt false fun y => χ y • η (Sum.inr y)

/-- **The split of the rest**: `p1nnRest χ η = p1nnRestN χ η + p1nnGF χ η`. -/
theorem p1nn_rest_split (χ : S2 → ℝ) (η : Section E2 twoSpheres) :
    p1nnRest χ η = p1nnRestN χ η + p1nnGF χ η := by
  funext w
  rcases w with y | y
  · change _ = _ + (0 : E2)
    rw [add_zero]; rfl
  · change η (Sum.inr y) = (1 - χ y) • η (Sum.inr y) + χ y • η (Sum.inr y)
    rw [← add_smul, sub_add_cancel, one_smul]

/-- `p1nnRestN` and `p1nnRest` agree on the main sphere. -/
lemma p1nn_restN_inl (χ : S2 → ℝ) (η : Section E2 twoSpheres) (y : S2) :
    p1nnRestN χ η (Sum.inl y) = p1nnRest χ η (Sum.inl y) := rfl

/-- `p1nnRestN` on the ghost sphere. -/
lemma p1nn_restN_inr (χ : S2 → ℝ) (η : Section E2 twoSpheres) (y : S2) :
    p1nnRestN χ η (Sum.inr y) = (1 - χ y) • η (Sum.inr y) := rfl

/-- `p1nnGF` on the ghost sphere. -/
lemma p1nn_gf_inr (χ : S2 → ℝ) (η : Section E2 twoSpheres) (y : S2) :
    p1nnGF χ η (Sum.inr y) = χ y • η (Sum.inr y) := rfl

/-- **The near rest vanishes at height `≤ H(5/2)`** on both spheres, for `χ = p1nnChiN`. -/
lemma p1nn_restN_low (b : Bool) (η : Section E2 twoSpheres) {y : S2}
    (hy : p1nsHt y ≤ p1nnHs (5 / 2)) : p1nnRestN p1nnChiN η (t4kkι b y) = 0 := by
  have h1 : p1nnChiN y = 1 := by
    change 1 - p1nsCut _ _ y = 1
    rw [p1nsCut_eq_zero p1nnChiN_lohi hy, sub_zero]
  cases b
  · change (1 - p1nnChiN y) • η (Sum.inr y) = (0 : E2)
    rw [h1, sub_self, zero_smul]
  · change (1 - p1nnChiN y) • _ = (0 : E2)
    rw [h1, sub_self, zero_smul]

end Split

/-! ## 4. Blocks of sections agreeing on one sphere -/

section Congr

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

/-- **Disc blocks of sections agreeing on the sphere `b`**, for a disc centred there. -/
lemma p1nn_discRep_congr_side (b : Bool) {i : Fin A.nd} {z : S2} (hz : A.center i = t4kkι b z)
    {ζ₁ ζ₂ : Section E' twoSpheres} (h : ∀ y, ζ₁ (t4kkι b y) = ζ₂ (t4kkι b y))
    (k : Fin (Module.finrank ℝ E')) :
    discRep (p1nsCst E' A) i k ζ₁ = discRep (p1nsCst E' A) i k ζ₂ := by
  funext p
  rw [p1ns_discRep_cst, p1ns_discRep_cst, hz, t4kk_discPt_side]
  exact congrArg (fun v => discCut p * crd k v) (h _)

include hA in
/-- **Neck blocks of sections agreeing on the sphere `b`**, at the node `ι_b e₂`. -/
lemma p1nn_neck_congr_side (b : Bool) {j : Fin A.nn} (hj : A.node j = t4kkι b (pt 2))
    {ζ₁ ζ₂ : Section E' twoSpheres} (h : ∀ y, ζ₁ (t4kkι b y) = ζ₂ (t4kkι b y))
    (k : Fin (Module.finrank ℝ E')) :
    neckConst (p1nsCst E' A) j k ζ₁ = neckConst (p1nsCst E' A) j k ζ₂ ∧
      neckRep (p1nsCst E' A) j k ζ₁ = neckRep (p1nsCst E' A) j k ζ₂ := by
  have hhol : A.hol j = nodeChart (t4kkι b (pt 2)) := by rw [hA j, hj]
  refine ⟨?_, funext fun p => ?_⟩
  · change crd k (ζ₁ (A.node j)) = crd k (ζ₂ (A.node j))
    rw [hj, h]
  · rw [p1ns_neckRep_cst, p1ns_neckRep_cst]
    change Real.smoothTransition p.1 * (crd k (ζ₁ (twoSpheres.polar (A.hol j)
        (p.1 + A.s0 j, p.2))) - crd k (ζ₁ (A.node j))) = Real.smoothTransition p.1 *
      (crd k (ζ₂ (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) - crd k (ζ₂ (A.node j)))
    rw [hhol, t4kk_polar_side, hj, h, h]

include hA in
/-- **The neck block of the near rest at `inl e₂` is that of the rest.** -/
theorem p1nn_restN_neck_inl (χ : S2 → ℝ) (η : Section E2 twoSpheres) {j : Fin A.nn}
    (hj : A.node j = Sum.inl (pt 2)) (k : Fin (Module.finrank ℝ E2)) :
    neckConst (p1nsCst E2 A) j k (p1nnRestN χ η) = neckConst (p1nsCst E2 A) j k (p1nnRest χ η) ∧
      neckRep (p1nsCst E2 A) j k (p1nnRestN χ η) = neckRep (p1nsCst E2 A) j k (p1nnRest χ η) :=
  p1nn_neck_congr_side hA true hj (fun y => p1nn_restN_inl χ η y) k

/-- **The main disc blocks of the near rest are those of the rest.** -/
theorem p1nn_restN_disc_inl (χ : S2 → ℝ) (η : Section E2 twoSpheres) {i : Fin A.nd} {z : S2}
    (hz : A.center i = Sum.inl z) (k : Fin (Module.finrank ℝ E2)) :
    discRep (p1nsCst E2 A) i k (p1nnRestN χ η) = discRep (p1nsCst E2 A) i k (p1nnRest χ η) :=
  p1nn_discRep_congr_side true hz (fun y => p1nn_restN_inl χ η y) k

/-- **The far ghost part vanishes on the main sphere**, so its main disc blocks are `0`. -/
theorem p1nn_gf_disc_inl (χ : S2 → ℝ) (η : Section E2 twoSpheres) {i : Fin A.nd} {z : S2}
    (hz : A.center i = Sum.inl z) (k : Fin (Module.finrank ℝ E2)) :
    discRep (p1nsCst E2 A) i k (p1nnGF χ η) = 0 := by
  funext p
  rw [p1ns_discRep_cst, hz, Pi.zero_apply, show (Sum.inl z : S22) = t4kkι true z from rfl,
    t4kk_discPt_side]
  change discCut p * crd k (0 : E2) = 0
  rw [map_zero, mul_zero]

end Congr

end GWMemoir
