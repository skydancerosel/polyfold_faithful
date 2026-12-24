import GWMemoir.General.StabilizationMapExists
import GWMemoir.General.DomainCompactnessGluing

/-!
# Gluing before and after the contraction of a sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Lemma 2.17 and Proposition 2.18.
Let the sphere `S²` be attached to the noded surface `X` at `x`, and let a surface be glued from `attach X x`, with the
parameter `A` at the new nodal pair and, if `x` is a nodal point, the parameter `B` at the pair of `0 ∈ S²`.  Without the
further marked point `1 ∈ S²` its stabilization is the surface which is glued from `X` with the parameter `A B / 4` at the
pair of `x`: if `A = B = 0` the sphere is contracted, otherwise it is a part of the glued surface.

## Main results

* `IsDetachPar x c₁ c`: the relation `c = A B / 4` between the parameters.
* `exists_detachIso_explicit`: the case `A ≠ 0`.
* `invS`, `exists_swapIso`: the inversion `ζ ↦ 1 / ζ` exchanges the attached spheres at the two points of a nodal pair;
  `exists_detachIso_swap`: the case `B ≠ 0`.
* `exists_attachGlueIso`: the case `A = B = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

open MarkedSurface

/-! ## 1. The parameters -/

section Detach

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {x : X.S} {ψ : OpenPartialHomeomorph X.S ℂ}

/-- **The parameters after the contraction**: the product of the two parameters on the sphere, divided by `4`, at the pair of
`x`, and the same parameters at the other pairs. -/
def IsDetachPar (x : X.S) (c₁ : PlumbingPar (attach X x)) (c : PlumbingPar X) : Prop :=
  ∀ y, c.at' y = open Classical in if y.1 = x ∨ (partner y).1 = x then
    c₁.at' (nodeBase X x) * c₁.at' (nodeOld x y) / 4 else c₁.at' (nodeOld x y)

lemma IsDetachPar.of_eq {c₁ : PlumbingPar (attach X x)} {c : PlumbingPar X} (hc : IsDetachPar x c₁ c) {y : nodalPts X}
    (hy : y.1 = x ∨ (partner y).1 = x) : c.at' y = c₁.at' (nodeBase X x) * c₁.at' (nodeOld x y) / 4 :=
  (hc y).trans (if_pos hy)

lemma IsDetachPar.of_ne {c₁ : PlumbingPar (attach X x)} {c : PlumbingPar X} (hc : IsDetachPar x c₁ c) {y : nodalPts X}
    (hy : ¬ (y.1 = x ∨ (partner y).1 = x)) : c.at' y = c₁.at' (nodeOld x y) :=
  (hc y).trans (if_neg hy)

/-- The parameters exist. -/
lemma exists_isDetachPar (x : X.S) (c₁ : PlumbingPar (attach X x)) : ∃ c, IsDetachPar x c₁ c := by
  classical
  have h1 : ∀ y : nodalPts X, ((partner y).1 = x ∨ (partner (partner y)).1 = x) ↔ (y.1 = x ∨ (partner y).1 = x) :=
    fun y => by rw [partner_partner]; exact or_comm
  have h2 : ∀ y, c₁.at' (nodeOld x (partner y)) = c₁.at' (nodeOld x y) := fun y => by
    rw [← partner_nodeOld, PlumbingPar.at_partner]
  obtain ⟨c, hc⟩ := PlumbingPar.exists_of_at (X := X) (fun y => if y.1 = x ∨ (partner y).1 = x then
    c₁.at' (nodeBase X x) * c₁.at' (nodeOld x y) / 4 else c₁.at' (nodeOld x y))
    (fun y => by simp only [h1, h2]) (fun y => by
      split_ifs
      · have a := c₁.norm_lt (nodeBase X x)
        have b := c₁.norm_lt (nodeOld x y)
        rw [norm_div, norm_mul, Complex.norm_ofNat]
        nlinarith [norm_nonneg (c₁.at' (nodeBase X x)), norm_nonneg (c₁.at' (nodeOld x y))]
      · exact c₁.norm_lt _)
  exact ⟨c, fun y => (hc y).trans (by congr)⟩

/-! ## 2. The parameter at the new node is not zero -/

/-- **The sphere is glued at `x`**: the surface glued from `attach X x`, with the parameter `A ≠ 0` at the new pair, is the
surface glued from `X` with the parameters of `IsDetachPar`; the points of `X` are mapped to themselves, and the point with
the coordinate `ζ` to the point with the coordinate `A ζ / 2` in the disc at `x`. -/
theorem exists_detachIso_explicit (h : AttachDisk 𝒟 x ψ) (c₁ : PlumbingPar (attach X x))
    (h0 : c₁.at' (nodeBase X x) ≠ 0) {c : PlumbingPar X} (hcc : IsDetachPar x c₁ c)
    {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) (hkψ : ∀ q ∈ ψ.symm '' closedBall 0 1, k.J q = X.j.J q)
    (hk₁ : (attachDisks 𝒟 twoScale h).AgreesOn (k.sum jStd)) :
    ∃ Θ : ((attachDisks 𝒟 twoScale h).glueC c₁ (k.sum jStd) hk₁).Iso (𝒟.glueC c k hk),
      (∀ q, (Sum.inl q : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ → q ∈ 𝒟.dom c ∧
        Θ.φ ((attachDisks 𝒟 twoScale h).proj c₁ (Sum.inl q)) = 𝒟.proj c q) ∧
      ∀ p, (Sum.inr p : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ →
        ψ.symm (c₁.at' (nodeBase X x) * zetaS p / 2) ∈ 𝒟.dom c ∧
          Θ.φ ((attachDisks 𝒟 twoScale h).proj c₁ (Sum.inr p)) =
            𝒟.proj c (ψ.symm (c₁.at' (nodeBase X x) * zetaS p / 2)) := by
  classical
  set b := c₁.at' (nodeBase X x) with hb
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 h0
  have hb1 : ‖b‖ < 1 := c₁.norm_lt _
  have hbi : c₁.at' (nodeInfty X x) = b := by rw [← partner_nodeBase, PlumbingPar.at_partner]
  set r : ℝ := ‖b‖ / 2 with hr
  have hr0 : 0 < r := half_pos hb0
  have hr2 : r < 1 / 2 := by rw [hr]; linarith
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  set u : ℂ := ‖b‖ / b with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, norm_norm, div_self hb0.ne']
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu1 ▸ one_ne_zero)
  have hub : u * b = 2 * r := by
    rw [hu, div_mul_cancel₀ _ h0, hr]; push_cast; ring
  -- the rotated coordinates on `X`
  let w : nodalPts X → ℂ := fun y => if y.1 = x then u else 1
  have hw : ∀ y, ‖w y‖ = 1 := fun y => by
    by_cases hy : y.1 = x
    · change ‖if y.1 = x then u else 1‖ = 1; rw [if_pos hy, hu1]
    · change ‖if y.1 = x then u else 1‖ = 1; rw [if_neg hy, norm_one]
  set 𝒟' := 𝒟.phase w hw with h𝒟'
  have h' : AttachDisk 𝒟' x (phaseChart ψ hu1) :=
    { hol := holChart_phase h.hol hu1
      mem := by rw [phaseChart_source]; exact h.mem
      zero := by rw [phaseChart_apply, h.zero, mul_zero]
      target := closedBall_subset_phaseChart hu1 h.target
      nodal := fun y hy => by
        change phaseChart (𝒟.chart y) (hw y) = _
        have h1 : w y = u := if_pos hy
        have h2 : ∀ {φ φ' : OpenPartialHomeomorph X.S ℂ} {a a' : ℂ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1), φ = φ' → a = a' →
            phaseChart φ ha = phaseChart φ' ha' := by rintro φ _ a _ ha ha' rfl rfl; rfl
        exact h2 _ _ (h.nodal y hy) h1
      disjoint := fun y hy => by
        rw [phaseChart_image, SmallDiskStructure.cdisk_eq_image le_rfl]
        change Disjoint ((phaseChart (𝒟.chart y) (hw y)).symm '' closedBall 0 1) _
        rw [phaseChart_image]
        have := h.disjoint y hy
        rwa [SmallDiskStructure.cdisk_eq_image le_rfl] at this
      marked := fun i hi => by rw [phaseChart_image]; exact h.marked i hi }
  have hk' : 𝒟'.AgreesOn k := fun y p hp => hk y p (by
    change p ∈ (phaseChart (𝒟.chart y) (hw y)).source ∧ ‖phaseChart (𝒟.chart y) (hw y) p‖ ≤ 1 at hp
    rw [phaseChart_source, phaseChart_apply, norm_mul, hw, one_mul] at hp; exact hp)
  have hkψ' : ∀ q ∈ (phaseChart ψ hu1).symm '' closedBall 0 1, k.J q = X.j.J q := by rwa [phaseChart_image]
  -- the parameters on `X`
  have hold : ∀ y, ‖c₁.at' (nodeOld x y)‖ < 1 := fun y => c₁.norm_lt _
  have holdp : ∀ y, c₁.at' (nodeOld x (partner y)) = c₁.at' (nodeOld x y) := fun y => by
    rw [← partner_nodeOld, PlumbingPar.at_partner]
  have hl : (1 : ℝ) < twoScale.1 := by have := twoScale.2; linarith
  have hrl : r / twoScale.1 ≤ 1 := by rw [div_le_one twoScale.pos]; linarith
  have hrln : ‖(r / twoScale.1 : ℂ)‖ = r / twoScale.1 := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0, abs_of_pos twoScale.pos]
  let P : nodalPts X → Prop := fun y => y.1 = x ∨ (partner y).1 = x
  have hPp : ∀ y, P (partner y) ↔ P y := fun y => by
    change _ ∨ (partner (partner y)).1 = x ↔ _; rw [partner_partner]; exact or_comm
  obtain ⟨ĉ, hĉ⟩ := PlumbingPar.exists_of_at (X := X)
    (fun y => if P y then c₁.at' (nodeOld x y) * (r / twoScale.1) else c₁.at' (nodeOld x y))
    (fun y => by simp only [hPp, holdp]) (fun y => by
      split_ifs
      · rw [norm_mul, hrln]
        exact (mul_le_of_le_one_right (norm_nonneg _) hrl).trans_lt (hold y)
      · exact hold y)
  have hĉx : twoScale.1 * ‖parAt x ĉ‖ < r := by
    by_cases hx : x ∈ nodalPts X
    · rw [parAt_of_eq x ĉ (y := ⟨x, hx⟩) rfl, hĉ, if_pos (Or.inl rfl), norm_mul, hrln]
      have := hold ⟨x, hx⟩
      have h1 := twoScale.pos
      calc twoScale.1 * (‖c₁.at' (nodeOld x ⟨x, hx⟩)‖ * (r / twoScale.1)) = ‖c₁.at' (nodeOld x ⟨x, hx⟩)‖ * r := by field_simp
        _ < r := by nlinarith
    · rw [parAt, dif_neg hx, norm_zero, mul_zero]; exact hr0
  -- the first change of the coordinates
  let v : nodalPts (attach X x) → ℂ := fun ξ => if ξ = nodeBase X x then u else 1
  have hv : ∀ ξ, ‖v ξ‖ = 1 := fun ξ => by
    by_cases hy : ξ = nodeBase X x
    · change ‖if _ then u else 1‖ = 1; rw [if_pos hy, hu1]
    · change ‖if _ then u else 1‖ = 1; rw [if_neg hy, norm_one]
  have hvb : v (nodeBase X x) = u := if_pos rfl
  have hvi : v (nodeInfty X x) = 1 := if_neg (nodeBase_ne_infty x).symm
  have hvo : ∀ y, v (nodeOld x y) = 1 := fun y => if_neg (nodeOld_ne_base x y)
  have hinl : ∀ {φ : OpenPartialHomeomorph X.S ℂ} {a : ℂ} (ha : ‖a‖ = 1),
      (chartInl (phaseChart φ ha) : OpenPartialHomeomorph (X.S ⊕ S2) ℂ).source = (chartInl φ).source ∧
        ∀ p ∈ (chartInl φ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ).source, chartInl (phaseChart φ ha) p = a * chartInl φ p := by
    intro φ a ha
    refine ⟨?_, ?_⟩
    · change Sum.inl '' (phaseChart φ ha).source = Sum.inl '' φ.source
      rw [phaseChart_source]
    · rintro _ ⟨q, hq, rfl⟩
      rw [chartInl_apply, chartInl_apply, phaseChart_apply]
  have hchart : ∀ ξ, ((attachDisks 𝒟' twoScale h').chart ξ).source = ((attachDisks 𝒟 twoScale h).chart ξ).source ∧
      ∀ p ∈ ((attachDisks 𝒟 twoScale h).chart ξ).source, (attachDisks 𝒟' twoScale h').chart ξ p = v ξ * (attachDisks 𝒟 twoScale h).chart ξ p := fun ξ => by
    change (attachChart 𝒟' x (phaseChart ψ hu1) twoScale ξ.1).source = (attachChart 𝒟 x ψ twoScale ξ.1).source ∧
      ∀ p ∈ (attachChart 𝒟 x ψ twoScale ξ.1).source, attachChart 𝒟' x (phaseChart ψ hu1) twoScale ξ.1 p = v ξ * attachChart 𝒟 x ψ twoScale ξ.1 p
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · rw [attachChart_base, attachChart_base, hvb]
      exact hinl hu1
    · rw [attachChart_infty, attachChart_infty, hvi]
      exact ⟨rfl, fun p _ => (one_mul _).symm⟩
    · rw [hvo]
      by_cases hy : y.1 = x
      · rw [attachChart_old_eq _ _ _ _ hy, attachChart_old_eq _ _ _ _ hy]
        exact ⟨rfl, fun p _ => (one_mul _).symm⟩
      · rw [attachChart_old_ne _ _ _ _ hy, attachChart_old_ne _ _ _ _ hy]
        have h1 := hinl (φ := 𝒟.chart y) (hw y)
        have h2 : w y = 1 := if_neg hy
        exact ⟨h1.1, fun p hp => (h1.2 p hp).trans (by rw [h2])⟩
  have hk₂ : (attachDisks 𝒟' twoScale h').AgreesOn (k.sum jStd) := attach_agreesOn h' hk' hkψ'
  obtain ⟨Θ₁, hΘ₁⟩ := SmallDiskStructure.exists_phaseIso (𝒟 := attachDisks 𝒟 twoScale h) (𝒟' := attachDisks 𝒟' twoScale h') hv
    (fun ξ => (hchart ξ).1) (fun ξ => (hchart ξ).2) (c := c₁) (c' := attachPar x twoScale ĉ r hr0 hr2 hĉx) (fun ξ => by
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · rw [attachPar_base, partner_nodeBase, hvb, hvi, mul_one, ← hb, hub]
      · rw [attachPar_infty, partner_nodeInfty, hvb, hvi, one_mul, hbi, hub]
      · rw [partner_nodeOld, hvo, hvo, one_mul, one_mul]
        by_cases hy : P y
        · rw [attachPar_old_of x y hy, hĉ, if_pos hy]
          have := twoScale.ne_zero
          field_simp
        · rw [attachPar_old_of_not x y hy, hĉ, if_neg hy]) hk₁ hk₂
  -- the sphere is removed
  let Θ₂ := attachIso h' hr0 hr2 hĉx hk' hkψ'
  -- the second change of the coordinates
  have huw : ∀ y, ‖(w y)⁻¹‖ = 1 := fun y => by rw [norm_inv, hw, inv_one]
  have hw0 : ∀ y, w y ≠ 0 := fun y => norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
  have hc : ∀ y, c.at' y = (w y)⁻¹ * (w (partner y))⁻¹ * ĉ.at' y := fun y => by
    have hur : u⁻¹ * (r : ℂ) = b / 2 := by
      rw [inv_mul_eq_iff_eq_mul₀ hu0]; linear_combination -(1 / 2 : ℂ) * hub
    have h2 : ((twoScale.1 : ℝ) : ℂ) = 2 := by simp [twoScale]
    have hwu : ∀ y : nodalPts X, y.1 = x → w y = u := fun y hy => if_pos hy
    have hw1 : ∀ y : nodalPts X, y.1 ≠ x → w y = 1 := fun y hy => if_neg hy
    rw [hcc y, hĉ]
    by_cases hy : P y
    · rw [if_pos hy, if_pos hy, h2]
      have e : (w y)⁻¹ * (w (partner y))⁻¹ = u⁻¹ := by
        rcases hy with hy | hy
        · rw [hwu y hy, hw1 _ (partner_ne_of_eq hy), inv_one, mul_one]
        · have h3 : y.1 ≠ x := by
            have := partner_ne_of_eq hy; rwa [partner_partner] at this
          rw [hwu _ hy, hw1 _ h3, inv_one, one_mul]
      rw [e]
      linear_combination (-(1 / 2 : ℂ) * c₁.at' (nodeOld x y)) * hur
    · have hy' : ¬ (y.1 = x ∨ (partner y).1 = x) := hy
      rw [if_neg hy, if_neg hy, hw1 _ fun h => hy' (Or.inl h), hw1 _ fun h => hy' (Or.inr h)]
      simp
  obtain ⟨Θ₃, hΘ₃⟩ := SmallDiskStructure.exists_phaseIso (𝒟 := 𝒟') (𝒟' := 𝒟) huw
    (fun y => by change _ = (phaseChart (𝒟.chart y) (hw y)).source; rw [phaseChart_source])
    (fun y p _ => by
      change _ = (w y)⁻¹ * phaseChart (𝒟.chart y) (hw y) p
      rw [phaseChart_apply, inv_mul_cancel_left₀ (hw0 y)]) (c := ĉ) (c' := c) hc hk' hk
  have key : ∀ a, a ∈ (attachDisks 𝒟 twoScale h).dom c₁ → ∀ q, q ∈ 𝒟'.dom ĉ →
      attachMap 𝒟' (phaseChart ψ hu1) ĉ r a = 𝒟'.proj ĉ q → q ∈ 𝒟.dom c ∧
        ((Θ₁.trans Θ₂).trans Θ₃).φ ((attachDisks 𝒟 twoScale h).proj c₁ a) = 𝒟.proj c q := fun a ha q hq e => by
    obtain ⟨a1, a2⟩ := hΘ₁ _ ha
    obtain ⟨a4, a5⟩ := hΘ₃ _ hq
    refine ⟨a4, ?_⟩
    change Θ₃.φ (Θ₂.φ (Θ₁.φ _)) = _
    rw [a2]
    exact (congrArg Θ₃.φ ((attachIso_proj h' hr0 hr2 hĉx hk' hkψ' a1).trans e)).trans a5
  refine ⟨(Θ₁.trans Θ₂).trans Θ₃, fun q hq => ?_, fun p hp => ?_⟩
  · exact key _ hq q (mem_dom_of_inl h' hr0 hr2 hĉx (hΘ₁ _ hq).1) rfl
  · have e : (phaseChart ψ hu1).symm (r * zetaS p) = ψ.symm (b * zetaS p / 2) := by
      rw [phaseChart_symm]; congr 1
      have hur : u⁻¹ * (r : ℂ) = b / 2 := by
        rw [inv_mul_eq_iff_eq_mul₀ hu0]; linear_combination -(1 / 2 : ℂ) * hub
      linear_combination zetaS p * hur
    exact key _ hp _ (e ▸ mem_dom_of_inr h' hr0 hr2 hĉx (hΘ₁ _ hp).1)
      (congrArg (𝒟'.proj ĉ) e)

end Detach

/-! ## 3. The inversion of the sphere -/

/-- **The inversion** `ζ ↦ 1 / ζ` of the sphere. -/
def invS (p : S2) : S2 := open Classical in if p = inftyS then zeroS else etaS.symm (zetaS p)

@[simp] lemma invS_infty : invS inftyS = zeroS := if_pos rfl

lemma invS_of_ne {p : S2} (h : p ≠ inftyS) : invS p = etaS.symm (zetaS p) := if_neg h

private lemma etaS_right_inv (z : ℂ) : etaS (etaS.symm z) = z := etaS.right_inv (by rw [etaS_target]; trivial)

private lemma etaS_symm_mem (z : ℂ) : etaS.symm z ∈ etaS.source := etaS.map_target (by rw [etaS_target]; trivial)

lemma etaS_invS {p : S2} (h : p ≠ inftyS) : etaS (invS p) = zetaS p := by
  rw [invS_of_ne h, etaS_right_inv]

@[simp] lemma invS_zero : invS zeroS = inftyS := by
  rw [invS_of_ne zeroS_ne_inftyS, zetaS_zeroS, ← etaS_inftyS, etaS.left_inv inftyS_mem_etaS]

lemma invS_mem_etaS {p : S2} (h : p ≠ inftyS) : invS p ∈ etaS.source := by
  rw [invS_of_ne h]; exact etaS_symm_mem _

lemma invS_eq_zeta_symm {p : S2} (h : p ≠ zeroS) : invS p = zetaS.symm (etaS p) := by
  by_cases h1 : p = inftyS
  · rw [h1, invS_infty, etaS_inftyS]; rfl
  have a1 := invS_mem_etaS h1
  have a2 := etaS_invS h1
  have a3 : zetaS p ≠ 0 := zetaS_ne_zero (mem_zetaS_source.2 h1) h
  have a4 : invS p ≠ inftyS := fun e => a3 (by rw [← a2, e, etaS_inftyS])
  have a5 := stereo_mul (mem_zetaS_source.2 a4) a1
  have a6 := stereo_mul (mem_zetaS_source.2 h1) (mem_etaS_source.2 h)
  rw [a2] at a5
  have a7 : zetaS (invS p) = etaS p := mul_right_cancel₀ a3 (a5.trans (by rw [mul_comm]; exact a6.symm))
  rw [← a7, zetaS.left_inv (mem_zetaS_source.2 a4)]

lemma zetaS_invS {p : S2} (h : p ≠ zeroS) : zetaS (invS p) = etaS p := by
  rw [invS_eq_zeta_symm h, zetaS_symm_apply]

lemma invS_ne_infty {p : S2} (h : p ≠ zeroS) : invS p ≠ inftyS := by
  rw [invS_eq_zeta_symm h]; exact mem_zetaS_source.1 (zetaS.map_target (by rw [zetaS_target]; trivial))

lemma invS_ne_zero {p : S2} (h : p ≠ inftyS) : invS p ≠ zeroS := mem_etaS_source.1 (invS_mem_etaS h)

@[simp] lemma invS_invS (p : S2) : invS (invS p) = p := by
  by_cases h : p = zeroS
  · rw [h, invS_zero, invS_infty]
  · rw [invS_of_ne (invS_ne_infty h), zetaS_invS h, etaS.left_inv (mem_etaS_source.2 h)]

/-- The inversion of the attached sphere. -/
def swapMap (M : Type) : M ⊕ S2 → M ⊕ S2 := Sum.map id invS

@[simp] lemma swapMap_inl {M : Type} (q : M) : swapMap M (Sum.inl q) = Sum.inl q := rfl

@[simp] lemma swapMap_inr {M : Type} (p : S2) : swapMap M (Sum.inr p) = Sum.inr (invS p) := rfl

lemma swapMap_swapMap {M : Type} (a : M ⊕ S2) : swapMap M (swapMap M a) = a := by
  rcases a with a | a <;> simp

lemma node_cases {m : ℕ} {X : NodalSurface m} (y : nodalPts X) {e : Sym2 X.S} (he : e ∈ X.nodes) :
    e = s(y.1, (partner y).1) ∨ (y.1 ∉ e ∧ (partner y).1 ∉ e) := by
  by_cases h1 : y.1 ∈ e
  · exact Or.inl (X.disjoint e he _ (pair_mem y) _ h1 (Sym2.mem_mk_left _ _))
  by_cases h2 : (partner y).1 ∈ e
  · exact Or.inl (X.disjoint e he _ (pair_mem y) _ h2 (Sym2.mem_mk_right _ _))
  · exact Or.inr ⟨h1, h2⟩

lemma partner_ne_coe {m : ℕ} {X : NodalSurface m} (y : nodalPts X) : (partner y).1 ≠ y.1 := partner_ne_of_eq rfl

lemma swapMap_nodes {m : ℕ} {X : NodalSurface m} (y : nodalPts X) :
    Sym2.map (swapMap X.S) '' attachNodes X y.1 ⊆ attachNodes X (partner y).1 := by
  have hne := partner_ne_coe y
  rintro _ ⟨e, he | ⟨e, he, rfl⟩, rfl⟩
  · rw [show e = _ from he]
    refine Or.inr ⟨_, pair_mem y, ?_⟩
    change s(attachPt X _ y.1, attachPt X _ (partner y).1) = s(Sum.inl y.1, Sum.inr (invS inftyS))
    rw [attachPt_self, attachPt_of_ne hne.symm, invS_infty]
  · rcases node_cases y he with rfl | ⟨h1, h2⟩
    · refine Or.inl ?_
      change s(swapMap X.S (attachPt X _ y.1), swapMap X.S (attachPt X _ (partner y).1)) = s(Sum.inl (partner y).1, Sum.inr inftyS)
      rw [attachPt_self, attachPt_of_ne hne, swapMap_inr, swapMap_inl, invS_zero, Sym2.eq_swap]
    · refine Or.inr ⟨e, he, ?_⟩
      induction e with
      | h a b =>
        have a1 : a ≠ y.1 := fun h => h1 (h ▸ Sym2.mem_mk_left _ _)
        have a2 : b ≠ y.1 := fun h => h1 (h ▸ Sym2.mem_mk_right _ _)
        have b1 : a ≠ (partner y).1 := fun h => h2 (h ▸ Sym2.mem_mk_left _ _)
        have b2 : b ≠ (partner y).1 := fun h => h2 (h ▸ Sym2.mem_mk_right _ _)
        change s(attachPt X _ a, attachPt X _ b) = s(swapMap X.S (attachPt X _ a), swapMap X.S (attachPt X _ b))
        rw [attachPt_of_ne a1, attachPt_of_ne a2, attachPt_of_ne b1, attachPt_of_ne b2]; rfl

lemma holMapAt_swapMap (X : NodalSurface 0) (x x' : X.S) (w : (attach X x).S) :
    HolMapAt (attach X x) (attach X x') (swapMap X.S) w := by
  rcases w with a | a
  · obtain ⟨φ, hφ, ha, -⟩ := p1so_exists_holChart X a
    have h1 : HolChart (X.j.sum jStd) (chartInl φ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ) :=
      holChart_chartInl ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
    refine ⟨(chartInl φ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ), ⟨h1.smooth, h1.smooth_symm, h1.holo⟩, ⟨a, ha, rfl⟩, ?_⟩
    exact HolInto.of_chart (X := attach X x') (ψ := (chartInl φ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ))
      ⟨h1.smooth, h1.smooth_symm, h1.holo⟩ analyticAt_id (by
        have h2 : (chartInl φ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ) (Sum.inl a) = φ a := chartInl_apply a
        exact h2.symm ▸ φ.map_source ha)
  · have hz : HolChart (X.j.sum jStd) (chartInr zetaS : OpenPartialHomeomorph (X.S ⊕ S2) ℂ) := holChart_chartInr holChart_zetaS
    have he : HolChart (X.j.sum jStd) (chartInr etaS : OpenPartialHomeomorph (X.S ⊕ S2) ℂ) := holChart_chartInr holChart_etaS
    by_cases h : a = inftyS
    · have h0 : a ≠ zeroS := fun e => zeroS_ne_inftyS (e.symm.trans h)
      refine ⟨(chartInr etaS : OpenPartialHomeomorph (X.S ⊕ S2) ℂ), ⟨he.smooth, he.smooth_symm, he.holo⟩,
        ⟨a, mem_etaS_source.2 h0, rfl⟩, ?_⟩
      have h2 : (chartInr etaS : OpenPartialHomeomorph (X.S ⊕ S2) ℂ) (Sum.inr a) = etaS a := chartInr_apply a
      refine (HolInto.of_chart (X := attach X x') (ψ := (chartInr zetaS : OpenPartialHomeomorph (X.S ⊕ S2) ℂ))
        ⟨hz.smooth, hz.smooth_symm, hz.holo⟩ analyticAt_id (by
          rw [chartInr_target, zetaS_target]; trivial)).congr (Eventually.of_forall fun z => ?_)
      change Sum.inr (zetaS.symm z) = (Sum.inr (invS (etaS.symm z)) : X.S ⊕ S2)
      rw [invS_eq_zeta_symm (mem_etaS_source.1 (etaS_symm_mem z)), etaS_right_inv]
    · refine ⟨(chartInr zetaS : OpenPartialHomeomorph (X.S ⊕ S2) ℂ), ⟨hz.smooth, hz.smooth_symm, hz.holo⟩,
        ⟨a, mem_zetaS_source.2 h, rfl⟩, ?_⟩
      refine (HolInto.of_chart (X := attach X x') (ψ := (chartInr etaS : OpenPartialHomeomorph (X.S ⊕ S2) ℂ))
        ⟨he.smooth, he.smooth_symm, he.holo⟩ analyticAt_id (by
          rw [chartInr_target, etaS_target]; trivial)).congr (Eventually.of_forall fun z => ?_)
      change Sum.inr (etaS.symm z) = (Sum.inr (invS (zetaS.symm z)) : X.S ⊕ S2)
      rw [invS_of_ne (mem_zetaS_source.1 (zetaS.map_target (by rw [zetaS_target]; trivial))), zetaS_symm_apply]

/-- **The spheres attached at the two points of a nodal pair** `{y, y'}`: the inversion is an isomorphism, for all structures
on `S`. -/
theorem exists_swapIso (X : NodalSurface 0) (y : nodalPts X) :
    ∃ Φ : (attach X y.1).Iso (attach X (partner y).1), (∀ a, Φ.φ a = swapMap X.S a) ∧
      ∀ k : AlmostComplexStructure E2 X.S, IsHolo Φ (k.sum jStd) (k.sum jStd) := by
  have key : ∀ X : NodalSurface 0, ∀ y : nodalPts X, ∃ Φ : (attach X y.1).Iso (attach X (partner y).1),
      ∀ a, Φ.φ a = swapMap X.S a := fun X y => by
    have hbij : Bijective (swapMap X.S) := ⟨LeftInverse.injective swapMap_swapMap, RightInverse.surjective swapMap_swapMap⟩
    let H : (attach X y.1).S ≃ₜ (attach X (partner y).1).S := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (swapMap X.S) hbij)
      (continuous_iff_continuousAt.2 fun w => (holMapAt_swapMap X y.1 (partner y).1 w).continuousAt)
    have hn : Sym2.map (swapMap X.S) '' attachNodes X y.1 = attachNodes X (partner y).1 := by
      refine (swapMap_nodes y).antisymm fun e he => ⟨Sym2.map (swapMap X.S) e, ?_, ?_⟩
      · have := swapMap_nodes (partner y) ⟨e, he, rfl⟩
        rwa [partner_partner] at this
      · induction e with
        | h a b => exact congrArg₂ (fun a b => s(a, b)) (swapMap_swapMap a) (swapMap_swapMap b)
    have hh := holMapAt_swapMap X y.1 (partner y).1
    exact ⟨isoOfHol H hh (holMapAt_symm_homeomorph H hh) (fun i => i.elim0) hn, fun a => rfl⟩
  obtain ⟨Φ, hΦ⟩ := key X y
  refine ⟨Φ, hΦ, fun k => ?_⟩
  obtain ⟨Φ', hΦ'⟩ := key (withJ X k) y
  have e : Φ'.φ = Φ.φ := Diffeomorph.ext fun a => (hΦ' a).trans (hΦ a).symm
  have h1 : IsHolDiffeo Φ'.φ (k.sum jStd) (k.sum jStd) := Φ'.holo
  rw [e] at h1
  exact h1

/-- An isomorphism which is the identity in the coordinates of two small disk structures. -/
theorem exists_chartIso {m : ℕ} {X Y : NodalSurface m} (g : X.Iso Y) {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y}
    (hch : ∀ ξ, ∀ p ∈ 𝒟.cdisk ξ 1, g.φ p ∈ (𝒟'.chart (nodalMap g ξ)).source ∧
      𝒟'.chart (nodalMap g ξ) (g.φ p) = 𝒟.chart ξ p)
    {c : PlumbingPar X} {c' : PlumbingPar Y} (hc : ∀ ξ, c'.at' (nodalMap g ξ) = c.at' ξ)
    {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 Y.S} (hg : IsHolo g k k') (hk : 𝒟.AgreesOn k)
    (hk' : 𝒟'.AgreesOn k') :
    ∃ Θ : (𝒟.glueC c k hk).Iso (𝒟'.glueC c' k' hk'), ∀ p ∈ 𝒟.dom c, g.φ p ∈ 𝒟'.dom c' ∧
      Θ.φ (𝒟.proj c p) = 𝒟'.proj c' (g.φ p) := by
  have hpt : ∀ ξ, ∀ w : ℂ, ‖w‖ ≤ 1 → g.φ (𝒟.pt ξ w) = 𝒟'.pt (nodalMap g ξ) w := fun ξ w hw => by
    obtain ⟨h1, h2⟩ := hch ξ _ (SmallDiskStructure.pt_mem_cdisk hw hw)
    rw [SmallDiskStructure.chart_pt hw] at h2
    exact (SmallDiskStructure.pt_chart h1).symm.trans (congrArg (𝒟'.pt (nodalMap g ξ)) h2)
  have hm : MapsDisks g 𝒟 𝒟' := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨ξ, hξ⟩ := SmallDiskStructure.mem_union.1 hp
      obtain ⟨h1, h2⟩ := hch ξ p hξ
      exact SmallDiskStructure.mem_union.2 ⟨_, h1, by rw [h2]; exact hξ.2⟩
    · intro hq
      obtain ⟨η, hη⟩ := SmallDiskStructure.mem_union.1 hq
      obtain ⟨ξ, rfl⟩ := nodalMap_surjective g η
      refine ⟨𝒟.pt ξ (𝒟'.chart (nodalMap g ξ) q), SmallDiskStructure.mem_union.2
        ⟨ξ, SmallDiskStructure.pt_mem_cdisk hη.2 hη.2⟩, ?_⟩
      rw [hpt ξ _ hη.2, SmallDiskStructure.pt_chart hη.1]
  have hr : ∀ ξ, rot g 𝒟 𝒟' ξ = 1 := fun ξ => by
    change 𝒟'.chart (nodalMap g ξ) (g.φ (𝒟.pt ξ 1)) = 1
    rw [(hch ξ _ (SmallDiskStructure.pt_mem_cdisk (by simp) (by simp))).2, SmallDiskStructure.chart_pt (by simp)]
  have ht : Transports g 𝒟 𝒟' c c' := fun ξ => by rw [twist, hr, hr, one_mul, one_mul]; exact hc ξ
  exact ⟨glueCIso hk hk' hm ht hg, fun p hp => ⟨(ht.mem_dom_iff hm p).2 hp, glueCIso_proj hm ht hg hp⟩⟩

/-! ## 4. The discs of the surface with an attached sphere -/

section Discs

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {x : X.S} {ψ : OpenPartialHomeomorph X.S ℂ}
  (h : AttachDisk 𝒟 x ψ) {r : ℝ} {a : X.S ⊕ S2}

lemma chart_attachDisks (ξ : nodalPts (attach X x)) :
    (attachDisks 𝒟 twoScale h).chart ξ = attachChart 𝒟 x ψ twoScale ξ.1 := rfl

private lemma norm_two_mul (z : ℂ) : ‖(2 : ℂ) * z‖ = 2 * ‖z‖ := by rw [norm_mul, Complex.norm_ofNat]

lemma mem_cdisk_base : a ∈ (attachDisks 𝒟 twoScale h).cdisk (nodeBase X x) r ↔
    ∃ q, a = Sum.inl q ∧ q ∈ ψ.source ∧ ‖ψ q‖ ≤ r := by
  change (a ∈ (attachChart 𝒟 x ψ twoScale (nodeBase X x).1).source ∧ ‖attachChart 𝒟 x ψ twoScale (nodeBase X x).1 a‖ ≤ r) ↔ _
  rw [attachChart_base]
  constructor
  · rintro ⟨⟨q, h1, rfl⟩, h2⟩; exact ⟨q, rfl, h1, by rwa [chartInl_apply] at h2⟩
  · rintro ⟨q, rfl, h1, h2⟩; exact ⟨⟨q, h1, rfl⟩, by rwa [chartInl_apply]⟩

lemma mem_cdisk_infty : a ∈ (attachDisks 𝒟 twoScale h).cdisk (nodeInfty X x) r ↔
    ∃ p, a = Sum.inr p ∧ p ∈ etaS.source ∧ 2 * ‖etaS p‖ ≤ r := by
  change (a ∈ (attachChart 𝒟 x ψ twoScale (nodeInfty X x).1).source ∧ ‖attachChart 𝒟 x ψ twoScale (nodeInfty X x).1 a‖ ≤ r) ↔ _
  rw [attachChart_infty]
  constructor
  · rintro ⟨⟨p, h1, rfl⟩, h2⟩
    rw [chartInr_apply, scl_two_apply, norm_two_mul] at h2
    exact ⟨p, rfl, by simpa using h1, h2⟩
  · rintro ⟨p, rfl, h1, h2⟩
    exact ⟨⟨p, by simpa using h1, rfl⟩, by rwa [chartInr_apply, scl_two_apply, norm_two_mul]⟩

lemma mem_cdisk_old_ne {y : nodalPts X} (hy : y.1 ≠ x) : a ∈ (attachDisks 𝒟 twoScale h).cdisk (nodeOld x y) r ↔
    ∃ q, a = Sum.inl q ∧ q ∈ 𝒟.cdisk y r := by
  change (a ∈ (attachChart 𝒟 x ψ twoScale (nodeOld x y).1).source ∧ ‖attachChart 𝒟 x ψ twoScale (nodeOld x y).1 a‖ ≤ r) ↔ _
  rw [attachChart_old_ne _ _ _ _ hy]
  constructor
  · rintro ⟨⟨q, h1, rfl⟩, h2⟩; exact ⟨q, rfl, h1, by rwa [chartInl_apply] at h2⟩
  · rintro ⟨q, rfl, h1, h2⟩; exact ⟨⟨q, h1, rfl⟩, by rwa [chartInl_apply]⟩

lemma mem_cdisk_old_eq {y : nodalPts X} (hy : y.1 = x) : a ∈ (attachDisks 𝒟 twoScale h).cdisk (nodeOld x y) r ↔
    ∃ p, a = Sum.inr p ∧ p ∈ zetaS.source ∧ 2 * ‖zetaS p‖ ≤ r := by
  change (a ∈ (attachChart 𝒟 x ψ twoScale (nodeOld x y).1).source ∧ ‖attachChart 𝒟 x ψ twoScale (nodeOld x y).1 a‖ ≤ r) ↔ _
  rw [attachChart_old_eq _ _ _ _ hy]
  constructor
  · rintro ⟨⟨p, h1, rfl⟩, h2⟩
    rw [chartInr_apply, scl_two_apply, norm_two_mul] at h2
    exact ⟨p, rfl, by simpa using h1, h2⟩
  · rintro ⟨p, rfl, h1, h2⟩
    exact ⟨⟨p, by simpa using h1, rfl⟩, by rwa [chartInr_apply, scl_two_apply, norm_two_mul]⟩

lemma inl_mem_dom {c₁ : PlumbingPar (attach X x)} {q : X.S} :
    (Sum.inl q : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ ↔
      (c₁.at' (nodeBase X x) ≠ 0 → ¬ (q ∈ ψ.source ∧ ‖ψ q‖ ≤ ‖c₁.at' (nodeBase X x)‖)) ∧
        ∀ y : nodalPts X, y.1 ≠ x → c₁.at' (nodeOld x y) ≠ 0 → q ∉ 𝒟.cdisk y ‖c₁.at' (nodeOld x y)‖ := by
  constructor
  · intro hq
    exact ⟨fun h0 h1 => hq _ h0 ((mem_cdisk_base h).2 ⟨q, rfl, h1⟩),
      fun y hy h0 h1 => hq _ h0 ((mem_cdisk_old_ne h hy).2 ⟨q, rfl, h1⟩)⟩
  · rintro ⟨h1, h2⟩ ξ h0 hξ
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · obtain ⟨q', e, h3⟩ := (mem_cdisk_base h).1 hξ
      cases Sum.inl_injective e; exact h1 h0 h3
    · obtain ⟨p, e, -⟩ := (mem_cdisk_infty h).1 hξ
      exact Sum.inl_ne_inr e
    · by_cases hy : y.1 = x
      · obtain ⟨p, e, -⟩ := (mem_cdisk_old_eq h hy).1 hξ
        exact Sum.inl_ne_inr e
      · obtain ⟨q', e, h3⟩ := (mem_cdisk_old_ne h hy).1 hξ
        cases Sum.inl_injective e; exact h2 y hy h0 h3

lemma inr_mem_dom {c₁ : PlumbingPar (attach X x)} {p : S2} :
    (Sum.inr p : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ ↔
      (c₁.at' (nodeBase X x) ≠ 0 → ¬ (p ∈ etaS.source ∧ 2 * ‖etaS p‖ ≤ ‖c₁.at' (nodeBase X x)‖)) ∧
        ∀ y : nodalPts X, y.1 = x → c₁.at' (nodeOld x y) ≠ 0 →
          ¬ (p ∈ zetaS.source ∧ 2 * ‖zetaS p‖ ≤ ‖c₁.at' (nodeOld x y)‖) := by
  have e0 : c₁.at' (nodeInfty X x) = c₁.at' (nodeBase X x) := by rw [← partner_nodeBase, PlumbingPar.at_partner]
  constructor
  · intro hq
    exact ⟨fun h0 h1 => hq (nodeInfty X x) (by rwa [e0]) ((mem_cdisk_infty h).2 ⟨p, rfl, by rwa [e0]⟩),
      fun y hy h0 h1 => hq _ h0 ((mem_cdisk_old_eq h hy).2 ⟨p, rfl, h1⟩)⟩
  · rintro ⟨h1, h2⟩ ξ h0 hξ
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · obtain ⟨q', e, h3⟩ := (mem_cdisk_base h).1 hξ
      exact Sum.inr_ne_inl e
    · obtain ⟨p', e, h3⟩ := (mem_cdisk_infty h).1 hξ
      cases Sum.inr_injective e
      rw [e0] at h0 h3; exact h1 h0 h3
    · by_cases hy : y.1 = x
      · obtain ⟨p', e, h3⟩ := (mem_cdisk_old_eq h hy).1 hξ
        cases Sum.inr_injective e; exact h2 y hy h0 h3
      · obtain ⟨q', e, h3⟩ := (mem_cdisk_old_ne h hy).1 hξ
        exact Sum.inr_ne_inl e

/-- A point of `X` which survives before the contraction survives after it. -/
lemma mem_dom_of_inl_mem {c₁ : PlumbingPar (attach X x)} {c : PlumbingPar X} (hc : IsDetachPar x c₁ c) {q : X.S}
    (hq : (Sum.inl q : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁) : q ∈ 𝒟.dom c := by
  obtain ⟨h1, h2⟩ := (inl_mem_dom h).1 hq
  intro y h0 h3
  by_cases hy : y.1 = x ∨ (partner y).1 = x
  · have e := hc.of_eq hy
    have h4 : c₁.at' (nodeBase X x) ≠ 0 ∧ c₁.at' (nodeOld x y) ≠ 0 := by
      constructor <;> intro h5 <;> exact h0 (by rw [e, h5]; simp)
    have h5 : ‖c.at' y‖ ≤ ‖c₁.at' (nodeBase X x)‖ ∧ ‖c.at' y‖ ≤ ‖c₁.at' (nodeOld x y)‖ := by
      have a := c₁.norm_lt (nodeBase X x)
      have b := c₁.norm_lt (nodeOld x y)
      rw [e, norm_div, norm_mul, Complex.norm_ofNat]
      constructor <;> nlinarith [norm_nonneg (c₁.at' (nodeBase X x)), norm_nonneg (c₁.at' (nodeOld x y))]
    by_cases h6 : y.1 = x
    · refine h1 h4.1 ⟨?_, ?_⟩
      · rw [← h.nodal y h6]; exact h3.1
      · rw [← h.nodal y h6]; exact h3.2.trans h5.1
    · exact h2 y h6 h4.2 (SmallDiskStructure.cdisk_mono h5.2 h3)
  · rw [hc.of_ne hy] at h0 h3
    exact h2 y (fun e => hy (Or.inl e)) h0 h3

end Discs

/-! ## 5. The parameter at the pair of `x` is not zero -/

private lemma nodalMap_eq {m : ℕ} {X Y : NodalSurface m} (g : X.Iso Y) {ξ : nodalPts X} {η : nodalPts Y} (h : g.φ ξ.1 = η.1) :
    nodalMap g ξ = η := Subtype.ext h

/-- **The sphere is glued at the partner of `x`**, for a nodal point `x = y` whose pair has the parameter `B ≠ 0`: the points
of `X` are mapped to themselves, and the point with the coordinate `ζ ≠ 0` to the point with the coordinate `B / (2 ζ)` in the
disc at the partner of `y`. -/
theorem exists_detachIso_swap {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} (y : nodalPts X)
    {ψ : OpenPartialHomeomorph X.S ℂ} (h : AttachDisk 𝒟 y.1 ψ) (c₁ : PlumbingPar (attach X y.1))
    (h0 : c₁.at' (nodeOld y.1 y) ≠ 0) {c : PlumbingPar X} (hc : IsDetachPar y.1 c₁ c)
    {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k)
    (hk₁ : (attachDisks 𝒟 twoScale h).AgreesOn (k.sum jStd)) :
    ∃ Θ : ((attachDisks 𝒟 twoScale h).glueC c₁ (k.sum jStd) hk₁).Iso (𝒟.glueC c k hk),
      (∀ q, (Sum.inl q : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ →
        Θ.φ ((attachDisks 𝒟 twoScale h).proj c₁ (Sum.inl q)) = 𝒟.proj c q) ∧
      ∀ p, p ≠ zeroS → (Sum.inr p : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ →
        𝒟.pt (partner y) (c₁.at' (nodeOld y.1 y) * etaS p / 2) ∈ 𝒟.dom c ∧
          Θ.φ ((attachDisks 𝒟 twoScale h).proj c₁ (Sum.inr p)) =
            𝒟.proj c (𝒟.pt (partner y) (c₁.at' (nodeOld y.1 y) * etaS p / 2)) := by
  have hne := partner_ne_coe y
  obtain ⟨Φ, hΦ, hΦk⟩ := exists_swapIso X y
  have h' : AttachDisk 𝒟 (partner y).1 (𝒟.chart (partner y)) := attachDisk_nodal (partner y)
  have eψ : 𝒟.chart y = ψ := h.nodal y rfl
  -- the nodal points
  have n1 : nodalMap Φ (nodeBase X y.1) = nodeOld (partner y).1 y := nodalMap_eq Φ (by
    rw [hΦ]; exact (attachPt_of_ne hne.symm).symm)
  have n2 : nodalMap Φ (nodeInfty X y.1) = nodeOld (partner y).1 (partner y) := nodalMap_eq Φ (by
    rw [hΦ]; change Sum.inr (invS inftyS) = attachPt X _ (partner y).1; rw [attachPt_self, invS_infty])
  have n3 : nodalMap Φ (nodeOld y.1 y) = nodeInfty X (partner y).1 := nodalMap_eq Φ (by
    rw [hΦ]; change swapMap X.S (attachPt X _ y.1) = _; rw [attachPt_self, swapMap_inr, invS_zero]; rfl)
  have n4 : nodalMap Φ (nodeOld y.1 (partner y)) = nodeBase X (partner y).1 := nodalMap_eq Φ (by
    rw [hΦ]; change swapMap X.S (attachPt X _ (partner y).1) = _; rw [attachPt_of_ne hne]; rfl)
  have n5 : ∀ z : nodalPts X, z.1 ≠ y.1 → z.1 ≠ (partner y).1 →
      nodalMap Φ (nodeOld y.1 z) = nodeOld (partner y).1 z := fun z h1 h2 => nodalMap_eq Φ (by
    rw [hΦ]; change swapMap X.S (attachPt X _ z.1) = attachPt X _ z.1
    rw [attachPt_of_ne h1, attachPt_of_ne h2]; rfl)
  -- the parameters
  obtain ⟨c₂, hc₂⟩ := PlumbingPar.exists_of_at (X := attach X (partner y).1) (fun η => c₁.at' (nodalMap Φ.symm η))
    (fun η => by rw [nodalMap_partner, PlumbingPar.at_partner]) (fun η => c₁.norm_lt _)
  have hc₂' : ∀ ξ, c₂.at' (nodalMap Φ ξ) = c₁.at' ξ := fun ξ => by
    rw [hc₂]; congr 1; exact Subtype.ext (Φ.φ.symm_apply_apply ξ.1)
  have hB : c₂.at' (nodeBase X (partner y).1) = c₁.at' (nodeOld y.1 y) := by
    rw [← n4, hc₂', ← partner_nodeOld, PlumbingPar.at_partner]
  have hA : c₂.at' (nodeOld (partner y).1 y) = c₁.at' (nodeBase X y.1) := by rw [← n1, hc₂']
  have hA' : c₂.at' (nodeOld (partner y).1 (partner y)) = c₁.at' (nodeBase X y.1) := by
    rw [← partner_nodeOld, PlumbingPar.at_partner, hA]
  have hd : IsDetachPar (partner y).1 c₂ c := fun z => by
    by_cases hz : z.1 = y.1 ∨ z.1 = (partner y).1
    · have h1 : z = y ∨ z = partner y := hz.imp Subtype.ext Subtype.ext
      have h2 : z.1 = (partner y).1 ∨ (partner z).1 = (partner y).1 := by
        rcases h1 with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      have h3 : z.1 = y.1 ∨ (partner z).1 = y.1 := by
        rcases h1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by rw [partner_partner])
      rw [if_pos h2, hc.of_eq h3, hB]
      rcases h1 with rfl | rfl
      · rw [hA]; ring
      · rw [hA', ← partner_nodeOld, PlumbingPar.at_partner]; ring
    · push Not at hz
      have h2 : ¬ (z.1 = (partner y).1 ∨ (partner z).1 = (partner y).1) := by
        rintro (h2 | h2)
        · exact hz.2 h2
        · exact hz.1 (by have := congrArg partner (Subtype.ext h2 : partner z = partner y)
                         rw [partner_partner, partner_partner] at this; rw [this])
      have h3 : ¬ (z.1 = y.1 ∨ (partner z).1 = y.1) := by
        rintro (h2 | h2)
        · exact hz.1 h2
        · exact hz.2 (by have := congrArg partner (Subtype.ext h2 : partner z = y)
                         rw [partner_partner] at this; rw [this])
      rw [if_neg h2, hc.of_ne h3, ← n5 z hz.1 hz.2, hc₂']
  have hkψ' : ∀ q ∈ (𝒟.chart (partner y)).symm '' closedBall 0 1, k.J q = X.j.J q := fun q hq =>
    hk (partner y) q (h'.norm_image.1 hq)
  have hk₂ : (attachDisks 𝒟 twoScale h').AgreesOn (k.sum jStd) := attach_agreesOn h' hk hkψ'
  -- the coordinates
  have hch : ∀ ξ, ∀ a ∈ (attachDisks 𝒟 twoScale h).cdisk ξ 1,
      Φ.φ a ∈ ((attachDisks 𝒟 twoScale h').chart (nodalMap Φ ξ)).source ∧
        (attachDisks 𝒟 twoScale h').chart (nodalMap Φ ξ) (Φ.φ a) = (attachDisks 𝒟 twoScale h).chart ξ a := by
    intro ξ a ha
    rw [hΦ]
    rcases nodal_cases y.1 ξ with rfl | rfl | ⟨z, rfl⟩
    · obtain ⟨q, rfl, h1, -⟩ := (mem_cdisk_base h).1 ha
      rw [n1, chart_attachDisks, chart_attachDisks, attachChart_old_ne _ _ _ _ hne.symm, attachChart_base, eψ]
      exact ⟨⟨q, h1, rfl⟩, rfl⟩
    · obtain ⟨p, rfl, h1, -⟩ := (mem_cdisk_infty h).1 ha
      have h2 := mem_etaS_source.1 h1
      rw [n2, chart_attachDisks, chart_attachDisks, attachChart_old_eq _ _ _ _ rfl, attachChart_infty, swapMap_inr]
      refine ⟨⟨_, by rw [scl_source]; exact mem_zetaS_source.2 (invS_ne_infty h2), rfl⟩, ?_⟩
      refine (chartInr_apply _).trans (Eq.trans ?_ (chartInr_apply _).symm)
      rw [scl_two_apply, scl_two_apply, zetaS_invS h2]
    · by_cases hz : z.1 = y.1
      · obtain rfl : z = y := Subtype.ext hz
        obtain ⟨p, rfl, h1, -⟩ := (mem_cdisk_old_eq h rfl).1 ha
        have h2 := mem_zetaS_source.1 h1
        rw [n3, chart_attachDisks, chart_attachDisks, attachChart_infty, attachChart_old_eq _ _ _ _ rfl, swapMap_inr]
        refine ⟨⟨_, by rw [scl_source]; exact invS_mem_etaS h2, rfl⟩, ?_⟩
        refine (chartInr_apply _).trans (Eq.trans ?_ (chartInr_apply _).symm)
        rw [scl_two_apply, scl_two_apply, etaS_invS h2]
      · obtain ⟨q, rfl, h1⟩ := (mem_cdisk_old_ne h hz).1 ha
        by_cases hz' : z.1 = (partner y).1
        · obtain rfl : z = partner y := Subtype.ext hz'
          rw [n4, chart_attachDisks, chart_attachDisks, attachChart_base, attachChart_old_ne _ _ _ _ hz]
          exact ⟨⟨q, h1.1, rfl⟩, rfl⟩
        · rw [n5 z hz hz', chart_attachDisks, chart_attachDisks, attachChart_old_ne _ _ _ _ hz', attachChart_old_ne _ _ _ _ hz]
          exact ⟨⟨q, h1.1, rfl⟩, rfl⟩
  obtain ⟨Θ₁, hΘ₁⟩ := exists_chartIso Φ hch hc₂' (hΦk k) hk₁ hk₂
  obtain ⟨Θ₂, h1, h2⟩ := exists_detachIso_explicit h' c₂ (by rwa [hB]) hd hk hkψ' hk₂
  refine ⟨Θ₁.trans Θ₂, fun q hq => ?_, fun p hp0 hp => ?_⟩
  · obtain ⟨a1, a2⟩ := hΘ₁ _ hq
    have e := hΦ (Sum.inl q : X.S ⊕ S2)
    replace a1 := Eq.mp (congrArg (· ∈ (attachDisks 𝒟 twoScale h').dom c₂) e) a1
    replace a2 := a2.trans (congrArg ((attachDisks 𝒟 twoScale h').proj c₂) e)
    exact (congrArg Θ₂.φ a2).trans (h1 q a1).2
  · obtain ⟨a1, a2⟩ := hΘ₁ _ hp
    have e := hΦ (Sum.inr p : X.S ⊕ S2)
    replace a1 := Eq.mp (congrArg (· ∈ (attachDisks 𝒟 twoScale h').dom c₂) e) a1
    replace a2 := a2.trans (congrArg ((attachDisks 𝒟 twoScale h').proj c₂) e)
    have h3 := h2 _ a1
    rw [hB, zetaS_invS hp0] at h3
    exact ⟨h3.1, (congrArg Θ₂.φ a2).trans h3.2⟩

/-! ## 6. Both parameters are zero -/

/-- The projection `S ⊔ S² → S_c ⊔ S²` is holomorphic. -/
private lemma holMapAt_sumProj_inl {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {x : X.S} {c : PlumbingPar X}
    {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) {q : X.S} (hq : q ∈ 𝒟.dom c) (z : 𝒟.Glued c) :
    HolMapAt (withJ (attach X x) (k.sum jStd)) (attach (𝒟.glueC c k hk) z)
      (Sum.map (𝒟.proj c) id : X.S ⊕ S2 → 𝒟.Glued c ⊕ S2) (Sum.inl q : X.S ⊕ S2) := by
  obtain ⟨φ, hφ, hqφ, -⟩ := p1so_exists_holChart (withJ X k) q
  obtain ⟨U, hU, hpU, hUd, hUi⟩ := GluingRel.exists_injOn (G := 𝒟.plumb c) hq
  set φ₁ := φ.restrOpen U hU with hφ₁
  have hφ₁h : P1soHolChart (withJ X k) φ₁ := SmallDiskStructure.P1soHolChart_restrOpen hφ hU
  have hs : φ₁.source = φ.source ∩ U := OpenPartialHomeomorph.restrOpen_source _ _ _
  have hd : φ₁.source ⊆ 𝒟.dom c := fun q hq => hUd (hs ▸ hq).2
  have hi : InjOn (𝒟.proj c) φ₁.source := hUi.mono fun q hq => (hs ▸ hq).2
  have hp₁ : q ∈ φ₁.source := hs ▸ ⟨hqφ, hpU⟩
  have h1 : HolChart (k.sum jStd) (chartInl φ₁ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ) :=
    holChart_chartInl ⟨hφ₁h.smooth, hφ₁h.smooth_symm, hφ₁h.holo⟩
  have h2 := SmallDiskStructure.pushChart_hol hd hi hk hφ₁h
  have h3 : HolChart ((𝒟.glueC c k hk).j.sum jStd)
      (chartInl (SmallDiskStructure.pushChart φ₁ hd hi) : OpenPartialHomeomorph (𝒟.Glued c ⊕ S2) ℂ) :=
    holChart_chartInl ⟨h2.smooth, h2.smooth_symm, h2.holo⟩
  have h5 : φ₁ q ∈ (chartInl (SmallDiskStructure.pushChart φ₁ hd hi) : OpenPartialHomeomorph (𝒟.Glued c ⊕ S2) ℂ).target := by
    rw [chartInl_target, SmallDiskStructure.pushChart_target]; exact φ₁.map_source hp₁
  have h4 : (chartInl φ₁ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ) (Sum.inl q) = φ₁ q := chartInl_apply q
  refine ⟨(chartInl φ₁ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ), ⟨h1.smooth, h1.smooth_symm, h1.holo⟩, ⟨q, hp₁, rfl⟩, ?_⟩
  exact HolInto.of_chart (X := attach (𝒟.glueC c k hk) z)
    (ψ := (chartInl (SmallDiskStructure.pushChart φ₁ hd hi) : OpenPartialHomeomorph (𝒟.Glued c ⊕ S2) ℂ))
    ⟨h3.smooth, h3.smooth_symm, h3.holo⟩ analyticAt_id (h4.symm ▸ h5)

private lemma holMapAt_sumProj_inr {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {x : X.S} {c : PlumbingPar X}
    {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) (p : S2) (z : 𝒟.Glued c) :
    HolMapAt (withJ (attach X x) (k.sum jStd)) (attach (𝒟.glueC c k hk) z)
      (Sum.map (𝒟.proj c) id : X.S ⊕ S2 → 𝒟.Glued c ⊕ S2) (Sum.inr p : X.S ⊕ S2) := by
  obtain ⟨ψ₀, hψ₀, ha⟩ : ∃ ψ : OpenPartialHomeomorph S2 ℂ, HolChart jStd ψ ∧ p ∈ ψ.source := by
    by_cases h : p = inftyS
    · exact ⟨etaS, holChart_etaS, h ▸ inftyS_mem_etaS⟩
    · exact ⟨zetaS, holChart_zetaS, mem_zetaS_source.2 h⟩
  have h1 : HolChart (k.sum jStd) (chartInr ψ₀ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ) := holChart_chartInr hψ₀
  have h1' : HolChart ((𝒟.glueC c k hk).j.sum jStd) (chartInr ψ₀ : OpenPartialHomeomorph (𝒟.Glued c ⊕ S2) ℂ) :=
    holChart_chartInr hψ₀
  refine ⟨(chartInr ψ₀ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ), ⟨h1.smooth, h1.smooth_symm, h1.holo⟩, ⟨p, ha, rfl⟩, ?_⟩
  exact HolInto.of_chart (X := attach (𝒟.glueC c k hk) z)
    (ψ := (chartInr ψ₀ : OpenPartialHomeomorph (𝒟.Glued c ⊕ S2) ℂ))
    ⟨h1'.smooth, h1'.smooth_symm, h1'.holo⟩ analyticAt_id (by
      have h2 : (chartInr ψ₀ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ) (Sum.inr p) = ψ₀ p := chartInr_apply p
      exact h2.symm ▸ ψ₀.map_source ha)

/-- **The sphere is not glued**: the surface glued from `attach X x` is the surface glued from `X` with the sphere attached. -/
theorem exists_attachGlueIso {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {x : X.S} {ψ : OpenPartialHomeomorph X.S ℂ}
    (h : AttachDisk 𝒟 x ψ) (c₁ : PlumbingPar (attach X x)) (hA : c₁.at' (nodeBase X x) = 0)
    (hB : ∀ y : nodalPts X, y.1 = x → c₁.at' (nodeOld x y) = 0) {c : PlumbingPar X} (hc : IsDetachPar x c₁ c)
    {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k)
    (hk₁ : (attachDisks 𝒟 twoScale h).AgreesOn (k.sum jStd)) :
    x ∈ 𝒟.dom c ∧ (∀ q, (Sum.inl q : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ ↔ q ∈ 𝒟.dom c) ∧
    (∀ p, (Sum.inr p : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁) ∧
    ∃ Θ : ((attachDisks 𝒟 twoScale h).glueC c₁ (k.sum jStd) hk₁).Iso (attach (𝒟.glueC c k hk) (𝒟.proj c x)),
      (∀ q ∈ 𝒟.dom c, Θ.φ ((attachDisks 𝒟 twoScale h).proj c₁ (Sum.inl q)) = Sum.inl (𝒟.proj c q)) ∧
      ∀ p, Θ.φ ((attachDisks 𝒟 twoScale h).proj c₁ (Sum.inr p)) = Sum.inr p := by
  have hAi : c₁.at' (nodeInfty X x) = 0 := by rw [← partner_nodeBase, PlumbingPar.at_partner, hA]
  have hB' : ∀ y : nodalPts X, (y.1 = x ∨ (partner y).1 = x) → c₁.at' (nodeOld x y) = 0 := fun y hy => by
    rcases hy with hy | hy
    · exact hB y hy
    · rw [← PlumbingPar.at_partner, partner_nodeOld]; exact hB _ hy
  have hcy : ∀ y, c.at' y = c₁.at' (nodeOld x y) := fun y => by
    by_cases hy : y.1 = x ∨ (partner y).1 = x
    · rw [hc.of_eq hy, hB' y hy, mul_zero, zero_div]
    · exact hc.of_ne hy
  have hl : ∀ q, (Sum.inl q : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ ↔ q ∈ 𝒟.dom c := fun q => by
    rw [inl_mem_dom]
    constructor
    · rintro ⟨-, h2⟩ y h0 h3
      rw [hcy] at h0 h3
      exact h2 y (fun e => h0 (hB y e)) h0 h3
    · intro hq
      refine ⟨fun h1 => absurd hA h1, fun y _ h0 h3 => hq y (by rwa [hcy]) (by rwa [hcy])⟩
  have hr : ∀ p, (Sum.inr p : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ := fun p =>
    (inr_mem_dom h).2 ⟨fun h1 => absurd hA h1, fun y hy h0 => absurd (hB y hy) h0⟩
  have hx : x ∈ 𝒟.dom c := fun y h0 h1 => by
    by_cases hy : y.1 = x
    · exact h0 (by rw [hcy, hB y hy])
    · exact disjoint_left.1 (h.disjoint y hy) (SmallDiskStructure.cdisk_mono (c.norm_lt y).le h1)
        (h.norm_image.2 ⟨h.mem, by rw [h.zero, norm_zero]; exact zero_le_one⟩)
  refine ⟨hx, hl, hr, ?_⟩
  have hrel : ∀ (ξ : nodalPts (attach X x)) (a b : X.S ⊕ S2), (attachDisks 𝒟 twoScale h).RelAt c₁ ξ a b ↔
      ∃ (y : nodalPts X) (q q' : X.S), ξ = nodeOld x y ∧ a = Sum.inl q ∧ b = Sum.inl q' ∧ 𝒟.RelAt c y q q' := by
    intro ξ a b
    constructor
    · rintro ⟨h0, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · exact absurd hA h0
      · exact absurd hAi h0
      · have hy : ¬ (y.1 = x ∨ (partner y).1 = x) := fun hy => h0 (hB' y hy)
        rw [chart_attachDisks, attachChart_old_ne _ _ _ _ fun e => hy (Or.inl e)] at h1 h2 h5
        rw [partner_nodeOld, chart_attachDisks, attachChart_old_ne _ _ _ _ fun e => hy (Or.inr e)] at h3 h4 h5
        obtain ⟨q, h1, rfl⟩ := h1
        obtain ⟨q', h3, rfl⟩ := h3
        exact ⟨y, q, q', rfl, rfl, rfl, by rwa [hcy],
          ⟨h1, (congrArg norm (chartInl_apply (M' := S2) (φ := 𝒟.chart y) q)).symm.trans_lt h2⟩,
          ⟨h3, (congrArg norm (chartInl_apply (M' := S2) (φ := 𝒟.chart (partner y)) q')).symm.trans_lt h4⟩,
          (congrArg₂ (· * ·) (chartInl_apply (M' := S2) (φ := 𝒟.chart y) q)
            (chartInl_apply (M' := S2) (φ := 𝒟.chart (partner y)) q')).symm.trans (h5.trans (hcy y).symm)⟩
    · rintro ⟨y, q, q', rfl, rfl, rfl, h0, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
      rw [hcy] at h0 h5
      have hy : ¬ (y.1 = x ∨ (partner y).1 = x) := fun hy => h0 (hB' y hy)
      have e1 : (attachDisks 𝒟 twoScale h).chart (nodeOld x y) = chartInl (𝒟.chart y) :=
        attachChart_old_ne _ _ _ _ fun e => hy (Or.inl e)
      have e2 : (attachDisks 𝒟 twoScale h).chart (partner (nodeOld x y)) = chartInl (𝒟.chart (partner y)) := by
        rw [partner_nodeOld]; exact attachChart_old_ne _ _ _ _ fun e => hy (Or.inr e)
      refine ⟨h0, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [e1]; exact ⟨q, h1, rfl⟩
      · rw [e1]; exact (congrArg norm (chartInl_apply (M' := S2) (φ := 𝒟.chart y) q)).trans_lt h2
      · rw [e2]; exact ⟨q', h3, rfl⟩
      · rw [e2]; exact (congrArg norm (chartInl_apply (M' := S2) (φ := 𝒟.chart (partner y)) q')).trans_lt h4
      · rw [e1, e2]
        exact (congrArg₂ (· * ·) (chartInl_apply (M' := S2) (φ := 𝒟.chart y) q)
          (chartInl_apply (M' := S2) (φ := 𝒟.chart (partner y)) q')).trans h5
  let P : X.S ⊕ S2 → 𝒟.Glued c ⊕ S2 := Sum.map (𝒟.proj c) id
  have hPat : ∀ y : nodalPts X, c.at' y = 0 → P (attachPt X x y.1) = attachPt (𝒟.glueC c k hk) (𝒟.proj c x) (𝒟.proj c y.1) :=
    fun y h0 => by
      by_cases hy : y.1 = x
      · rw [hy, attachPt_self, attachPt_self]; rfl
      · have : 𝒟.proj c y.1 ≠ 𝒟.proj c x := fun e => hy ((SmallDiskStructure.proj_nodal_eq_iff h0 hx).1 e)
        rw [attachPt_of_ne hy, attachPt_of_ne this]; rfl
  suffices hiso : ∃ Θ : ((attachDisks 𝒟 twoScale h).glueC c₁ (k.sum jStd) hk₁).Iso (attach (𝒟.glueC c k hk) (𝒟.proj c x)),
      ∀ a ∈ (attachDisks 𝒟 twoScale h).dom c₁, Θ.φ ((attachDisks 𝒟 twoScale h).proj c₁ a) = P a by
    obtain ⟨Θ, hΘ⟩ := hiso
    exact ⟨Θ, fun q hq => hΘ _ ((hl q).2 hq), fun p => hΘ _ (hr p)⟩
  refine exists_gluedIso (Y := attach (𝒟.glueC c k hk) (𝒟.proj c x)) hk₁ (P := P) (c := c₁) ?_ ?_ ?_
    (fun i => i.elim0) ?_
  · -- holomorphic
    rintro (q | p) hq
    · exact holMapAt_sumProj_inl hk ((hl q).1 hq) _
    · exact holMapAt_sumProj_inr hk p _
  · -- onto
    rintro (w | p)
    · obtain ⟨q, hq, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) w
      exact ⟨Sum.inl q, (hl q).2 hq, rfl⟩
    · exact ⟨Sum.inr p, hr p, rfl⟩
  · -- the fibres
    rintro (q | p) hq (q' | p') hq'
    · have hq := (hl q).1 hq
      have hq' := (hl q').1 hq'
      constructor
      · intro e
        rcases (SmallDiskStructure.proj_eq_iff hq hq').1 (Sum.inl_injective e) with rfl | ⟨y, hy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨_, (hrel _ _ _).2 ⟨y, q, q', rfl, rfl, rfl, hy⟩⟩
      · rintro (e | ⟨ξ, hξ⟩)
        · rw [e]
        · obtain ⟨y, a, b, -, e1, e2, h3⟩ := (hrel _ _ _).1 hξ
          cases Sum.inl_injective e1; cases Sum.inl_injective e2
          exact congrArg Sum.inl h3.proj_eq
    · constructor
      · intro e; exact absurd e Sum.inl_ne_inr
      · rintro (e | ⟨ξ, hξ⟩)
        · exact absurd e Sum.inl_ne_inr
        · obtain ⟨y, a, b, -, e1, e2, h3⟩ := (hrel _ _ _).1 hξ
          exact absurd e2 Sum.inr_ne_inl
    · constructor
      · intro e; exact absurd e Sum.inr_ne_inl
      · rintro (e | ⟨ξ, hξ⟩)
        · exact absurd e Sum.inr_ne_inl
        · obtain ⟨y, a, b, -, e1, e2, h3⟩ := (hrel _ _ _).1 hξ
          exact absurd e1 Sum.inr_ne_inl
    · constructor
      · intro e; exact Or.inl (congrArg Sum.inr (Sum.inr_injective e))
      · rintro (e | ⟨ξ, hξ⟩)
        · rw [e]
        · obtain ⟨y, a, b, -, e1, e2, h3⟩ := (hrel _ _ _).1 hξ
          exact absurd e1 Sum.inr_ne_inl
  · -- the nodal pairs
    intro e
    constructor
    · rintro (he | ⟨e', ⟨y, h0, rfl⟩, rfl⟩)
      · refine ⟨nodeBase X x, hA, ?_⟩
        rw [partner_nodeBase]; exact he
      · refine ⟨nodeOld x y, by rw [← hcy]; exact h0, ?_⟩
        rw [partner_nodeOld]
        have h1 := hPat y h0
        have h2 := hPat (partner y) (by rwa [PlumbingPar.at_partner])
        exact congrArg₂ (fun a b => s(a, b)) h1.symm h2.symm
    · rintro ⟨ξ, h0, rfl⟩
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · rw [partner_nodeBase]; exact Or.inl rfl
      · rw [partner_nodeInfty]; exact Or.inl Sym2.eq_swap
      · rw [partner_nodeOld]
        have h0' : c.at' y = 0 := by rw [hcy]; exact h0
        have h1 := hPat y h0'
        have h2 := hPat (partner y) (by rwa [PlumbingPar.at_partner])
        exact Or.inr ⟨_, ⟨y, h0', rfl⟩, (congrArg₂ (fun a b => s(a, b)) h1 h2).symm⟩

end GWMemoir.General
