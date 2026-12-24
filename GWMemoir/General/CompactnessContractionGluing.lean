import GWMemoir.General.BubbleTreeSphereGluing
import GWMemoir.General.DiskSymmetry

/-!
# A surface glued along a sphere with two special points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 and Theorem 2.2.  Let the sphere `S²` be attached
to the noded surface `X` at a point `x` (`attach X x`).  If the parameter of the new node is not `0`, then the surface glued
from `attach X x` is a surface glued from `X`: the sphere disappears.  In `BubbleTreeSphereGluing` this is proved for the
parameters `2 r`, `0 < r < 1/2`, of the new node; the general case follows by a rotation of the coordinates.

## Main results

* `PlumbingPar.exists_of_at`: parameters with given values at the nodal points.
* `SmallDiskStructure.phase`: the small disk structure with the coordinates `u_x z_x`, `|u_x| = 1`.
* `SmallDiskStructure.exists_phaseIso`: the surfaces glued with `z_x` and with `u_x z_x`.
* **`exists_detachIso`**: the surface glued from `attach X x` as a surface glued from `X`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Parameters and rotated coordinates -/

/-- Plumbing parameters with given values at the nodal points. -/
lemma PlumbingPar.exists_of_at (f : nodalPts X → ℂ) (hf : ∀ y, f (partner y) = f y) (hn : ∀ y, ‖f y‖ < 1) :
    ∃ c : PlumbingPar X, ∀ y, c.at' y = f y := by
  have h1 : ∀ e : X.nodes, ∃ y : nodalPts X, nodeOf y = e := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∈ nodalPts X := ⟨s(a, b), he, Sym2.mem_mk_left _ _⟩
      exact ⟨⟨a, ha⟩, Subtype.ext (X.disjoint _ (nodeOf ⟨a, ha⟩).2 _ he a (mem_nodeOf _) (Sym2.mem_mk_left _ _))⟩
  choose g hg using h1
  refine ⟨⟨fun e => f (g e), fun e => hn _⟩, fun y => ?_⟩
  change f (g (nodeOf y)) = f y
  have h2 : (g (nodeOf y)).1 ∈ (nodeOf y).1 := by
    have := mem_nodeOf (g (nodeOf y)); rwa [hg] at this
  rw [nodeOf_eq] at h2
  rcases Sym2.mem_iff.1 h2 with h3 | h3
  · rw [Subtype.ext h3]
  · rw [Subtype.ext h3, hf]

/-- The coordinate `u φ`. -/
def phaseChart {M : Type} [TopologicalSpace M] (φ : OpenPartialHomeomorph M ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    OpenPartialHomeomorph M ℂ :=
  φ.trans (Homeomorph.mulLeft₀ u (norm_ne_zero_iff.1 (hu ▸ one_ne_zero))).toOpenPartialHomeomorph

section Phase

variable {M : Type} [TopologicalSpace M] {φ : OpenPartialHomeomorph M ℂ} {u : ℂ} (hu : ‖u‖ = 1)

@[simp] lemma phaseChart_apply (p : M) : phaseChart φ hu p = u * φ p := rfl

@[simp] lemma phaseChart_source : (phaseChart φ hu).source = φ.source := by simp [phaseChart]

lemma phaseChart_symm (z : ℂ) : (phaseChart φ hu).symm z = φ.symm (u⁻¹ * z) := by
  have h0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  change φ.symm ((Homeomorph.mulLeft₀ u h0).symm z) = _
  congr 1

lemma mem_phaseChart_target {z : ℂ} : z ∈ (phaseChart φ hu).target ↔ u⁻¹ * z ∈ φ.target := by
  have h0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  rw [phaseChart, OpenPartialHomeomorph.trans_target]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

lemma phaseChart_image {r : ℝ} : (phaseChart φ hu).symm '' closedBall 0 r = φ.symm '' closedBall 0 r := by
  have h0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  have hn : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨u⁻¹ * z, ?_, (phaseChart_symm hu z).symm⟩
    rw [mem_closedBall_zero_iff] at hz ⊢; rwa [norm_mul, hn, one_mul]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨u * z, ?_, by rw [phaseChart_symm, inv_mul_cancel_left₀ h0]⟩
    rw [mem_closedBall_zero_iff] at hz ⊢; rwa [norm_mul, hu, one_mul]

lemma closedBall_subset_phaseChart {r : ℝ} (h : closedBall 0 r ⊆ φ.target) :
    closedBall 0 r ⊆ (phaseChart φ hu).target := fun z hz => by
  rw [mem_phaseChart_target]
  refine h ?_
  rw [mem_closedBall_zero_iff] at hz ⊢
  rwa [norm_mul, norm_inv, hu, inv_one, one_mul]

end Phase

lemma holChart_phase {φ : OpenPartialHomeomorph X.S ℂ} (h : P1soHolChart X φ) {u : ℂ} (hu : ‖u‖ = 1) :
    P1soHolChart X (phaseChart φ hu) := by
  have h0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  have hφ : HolChart X.j φ := ⟨h.smooth, h.smooth_symm, h.holo⟩
  have h1 : ContDiff ℝ ∞ (Homeomorph.mulLeft₀ u h0) :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ => u * z)
  have h2 : ContDiff ℝ ∞ (Homeomorph.mulLeft₀ u h0).symm :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ => u⁻¹ * z)
  have h3 := holChart_trans (k := X.j) hφ.smoothChart (Homeomorph.mulLeft₀ u h0) h1 h2 fun z hz v => by
    have hd : ∀ v, fderiv ℝ (Homeomorph.mulLeft₀ u h0) z v = u * v := fun v => by
      have h2 : HasFDerivAt (Homeomorph.mulLeft₀ u h0) ((ContinuousLinearMap.mul ℝ ℂ) u) z :=
        ((ContinuousLinearMap.mul ℝ ℂ) u).hasFDerivAt
      rw [h2.fderiv]; rfl
    rw [hd, hd, readE_of_holChart hφ hz, nodeBel_Jc_apply]; ring
  exact ⟨h3.smooth, h3.smooth_symm, h3.holo⟩

/-- **The small disk structure with the coordinates `u_x z_x`**, `|u_x| = 1`. -/
def SmallDiskStructure.phase (𝒟 : SmallDiskStructure X) (u : nodalPts X → ℂ) (hu : ∀ y, ‖u y‖ = 1) :
    SmallDiskStructure X where
  chart y := phaseChart (𝒟.chart y) (hu y)
  hol y := holChart_phase (𝒟.hol y) (hu y)
  mem y := by rw [phaseChart_source]; exact 𝒟.mem y
  zero y := by rw [phaseChart_apply, 𝒟.zero, mul_zero]
  target y := closedBall_subset_phaseChart (hu y) (𝒟.target y)
  disjoint y y' h := by rw [phaseChart_image, phaseChart_image]; exact 𝒟.disjoint y y' h
  marked y i := by rw [phaseChart_image]; exact 𝒟.marked y i

/-- **The change of the coordinates by rotations** `z'_y = u_y z_y`: the surfaces glued with the parameters `c_y` and
`u_y u_{y'} c_y` agree. -/
theorem SmallDiskStructure.exists_phaseIso {𝒟 𝒟' : SmallDiskStructure X} {u : nodalPts X → ℂ} (hu : ∀ y, ‖u y‖ = 1)
    (hs : ∀ y, (𝒟'.chart y).source = (𝒟.chart y).source) (hch : ∀ y, ∀ p ∈ (𝒟.chart y).source, 𝒟'.chart y p = u y * 𝒟.chart y p)
    {c c' : PlumbingPar X} (hc : ∀ y, c'.at' y = u y * u (partner y) * c.at' y)
    {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) (hk' : 𝒟'.AgreesOn k) :
    ∃ Θ : (𝒟.glueC c k hk).Iso (𝒟'.glueC c' k hk'), ∀ p ∈ 𝒟.dom c, p ∈ 𝒟'.dom c' ∧ Θ.φ (𝒟.proj c p) = 𝒟'.proj c' p := by
  have hcd : ∀ y r, 𝒟'.cdisk y r = 𝒟.cdisk y r := fun y r => by
    ext p
    change (p ∈ (𝒟'.chart y).source ∧ ‖𝒟'.chart y p‖ ≤ r) ↔ (p ∈ (𝒟.chart y).source ∧ ‖𝒟.chart y p‖ ≤ r)
    rw [hs]
    refine and_congr_right fun hp => ?_
    rw [hch y p hp, norm_mul, hu, one_mul]
  have hm : MapsDisks (NodalSurface.Iso.refl X) 𝒟 𝒟' := by
    have h1 : ((NodalSurface.Iso.refl X).φ : X.S → X.S) = id := rfl
    have h2 : 𝒟'.union = 𝒟.union := by rw [union, union]; exact iUnion_congr fun y => hcd y 1
    rw [MapsDisks, h1, image_id, h2]
  have hrot : ∀ y, rot (NodalSurface.Iso.refl X) 𝒟 𝒟' y = u y := fun y => by
    change 𝒟'.chart y (𝒟.pt y 1) = u y
    rw [hch y _ (pt_mem_source (by simp)), chart_pt (by simp), mul_one]
  have ht : Transports (NodalSurface.Iso.refl X) 𝒟 𝒟' c c' := fun y => by
    rw [twist, hrot, hrot]; exact hc y
  refine ⟨glueCIso hk hk' hm ht (isHolo_refl k), fun p hp => ⟨?_, glueCIso_proj hm ht (isHolo_refl k) hp⟩⟩
  exact (ht.mem_dom_iff hm p).2 hp

/-! ## 2. The sphere is removed -/

variable {𝒟 : SmallDiskStructure X} {x : X.S} {ψ : OpenPartialHomeomorph X.S ℂ} {l : SphereScale}

/-- **A sphere with at most one further special point disappears if it is glued**: a surface glued from `attach X x`, with
the parameter `c₁ ≠ 0` at the new node, is isomorphic to a surface glued from `X`, and the points of `X` are mapped to
themselves. -/
theorem exists_detachIso (h : AttachDisk 𝒟 x ψ) (c₁ : PlumbingPar (attach X x)) (h0 : c₁.at' (nodeBase X x) ≠ 0)
    {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) (hkψ : ∀ q ∈ ψ.symm '' closedBall 0 1, k.J q = X.j.J q)
    (hk₁ : (attachDisks 𝒟 l h).AgreesOn (k.sum jStd)) :
    ∃ (c : PlumbingPar X) (Θ : ((attachDisks 𝒟 l h).glueC c₁ (k.sum jStd) hk₁).Iso (𝒟.glueC c k hk)),
      (∀ q, (Sum.inl q : X.S ⊕ S2) ∈ (attachDisks 𝒟 l h).dom c₁ → q ∈ 𝒟.dom c ∧
        Θ.φ ((attachDisks 𝒟 l h).proj c₁ (Sum.inl q)) = 𝒟.proj c q) ∧
      ∀ y, ‖c.at' y‖ ≤ ‖c₁.at' (nodeOld x y)‖ := by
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
  have hl : (1 : ℝ) < l.1 := by have := l.2; linarith
  have hrl : r / l.1 ≤ 1 := by rw [div_le_one l.pos]; linarith
  have hrln : ‖(r / l.1 : ℂ)‖ = r / l.1 := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0, abs_of_pos l.pos]
  let P : nodalPts X → Prop := fun y => y.1 = x ∨ (partner y).1 = x
  have hPp : ∀ y, P (partner y) ↔ P y := fun y => by
    change _ ∨ (partner (partner y)).1 = x ↔ _; rw [partner_partner]; exact or_comm
  obtain ⟨ĉ, hĉ⟩ := PlumbingPar.exists_of_at (X := X)
    (fun y => if P y then c₁.at' (nodeOld x y) * (r / l.1) else c₁.at' (nodeOld x y))
    (fun y => by simp only [hPp, holdp]) (fun y => by
      split_ifs
      · rw [norm_mul, hrln]
        exact (mul_le_of_le_one_right (norm_nonneg _) hrl).trans_lt (hold y)
      · exact hold y)
  have hĉx : l.1 * ‖parAt x ĉ‖ < r := by
    by_cases hx : x ∈ nodalPts X
    · rw [parAt_of_eq x ĉ (y := ⟨x, hx⟩) rfl, hĉ, if_pos (Or.inl rfl), norm_mul, hrln]
      have := hold ⟨x, hx⟩
      have h1 := l.pos
      calc l.1 * (‖c₁.at' (nodeOld x ⟨x, hx⟩)‖ * (r / l.1)) = ‖c₁.at' (nodeOld x ⟨x, hx⟩)‖ * r := by field_simp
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
  have hchart : ∀ ξ, ((attachDisks 𝒟' l h').chart ξ).source = ((attachDisks 𝒟 l h).chart ξ).source ∧
      ∀ p ∈ ((attachDisks 𝒟 l h).chart ξ).source, (attachDisks 𝒟' l h').chart ξ p = v ξ * (attachDisks 𝒟 l h).chart ξ p := fun ξ => by
    change (attachChart 𝒟' x (phaseChart ψ hu1) l ξ.1).source = (attachChart 𝒟 x ψ l ξ.1).source ∧
      ∀ p ∈ (attachChart 𝒟 x ψ l ξ.1).source, attachChart 𝒟' x (phaseChart ψ hu1) l ξ.1 p = v ξ * attachChart 𝒟 x ψ l ξ.1 p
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
  have hk₂ : (attachDisks 𝒟' l h').AgreesOn (k.sum jStd) := attach_agreesOn h' hk' hkψ'
  obtain ⟨Θ₁, hΘ₁⟩ := SmallDiskStructure.exists_phaseIso (𝒟 := attachDisks 𝒟 l h) (𝒟' := attachDisks 𝒟' l h') hv
    (fun ξ => (hchart ξ).1) (fun ξ => (hchart ξ).2) (c := c₁) (c' := attachPar x l ĉ r hr0 hr2 hĉx) (fun ξ => by
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · rw [attachPar_base, partner_nodeBase, hvb, hvi, mul_one, ← hb, hub]
      · rw [attachPar_infty, partner_nodeInfty, hvb, hvi, one_mul, hbi, hub]
      · rw [partner_nodeOld, hvo, hvo, one_mul, one_mul]
        by_cases hy : P y
        · rw [attachPar_old_of x y hy, hĉ, if_pos hy]
          have := l.ne_zero
          field_simp
        · rw [attachPar_old_of_not x y hy, hĉ, if_neg hy]) hk₁ hk₂
  -- the sphere is removed
  let Θ₂ := attachIso h' hr0 hr2 hĉx hk' hkψ'
  -- the second change of the coordinates
  have huw : ∀ y, ‖(w y)⁻¹‖ = 1 := fun y => by rw [norm_inv, hw, inv_one]
  obtain ⟨c, hc⟩ := PlumbingPar.exists_of_at (X := X) (fun y => (w y)⁻¹ * (w (partner y))⁻¹ * ĉ.at' y)
    (fun y => by rw [partner_partner, PlumbingPar.at_partner, mul_comm (w (partner y))⁻¹]) (fun y => by
      rw [norm_mul, norm_mul, huw, huw, one_mul, one_mul]; exact ĉ.norm_lt y)
  have hw0 : ∀ y, w y ≠ 0 := fun y => norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
  obtain ⟨Θ₃, hΘ₃⟩ := SmallDiskStructure.exists_phaseIso (𝒟 := 𝒟') (𝒟' := 𝒟) huw
    (fun y => by change _ = (phaseChart (𝒟.chart y) (hw y)).source; rw [phaseChart_source])
    (fun y p _ => by
      change _ = (w y)⁻¹ * phaseChart (𝒟.chart y) (hw y) p
      rw [phaseChart_apply, inv_mul_cancel_left₀ (hw0 y)]) (c := ĉ) (c' := c) hc hk' hk
  refine ⟨c, (Θ₁.trans Θ₂).trans Θ₃, fun q hq => ?_, fun y => ?_⟩
  · obtain ⟨a1, a2⟩ := hΘ₁ _ hq
    have a3 := mem_dom_of_inl h' hr0 hr2 hĉx a1
    obtain ⟨a4, a5⟩ := hΘ₃ _ a3
    refine ⟨a4, ?_⟩
    change Θ₃.φ (Θ₂.φ (Θ₁.φ _)) = _
    rw [a2]
    exact (congrArg Θ₃.φ (attachIso_proj h' hr0 hr2 hĉx hk' hkψ' a1)).trans a5
  · rw [hc, norm_mul, norm_mul, huw, huw, one_mul, one_mul, hĉ]
    split_ifs
    · rw [norm_mul, hrln]
      exact mul_le_of_le_one_right (norm_nonneg _) hrl
    · exact le_rfl

end GWMemoir.General
