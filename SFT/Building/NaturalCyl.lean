import SFT.Building.NaturalSection
import SFT.Building.DropCylinderAngle
import GWMemoir.General.DiskStructureExists

/-!
# Coordinates on a sphere with two punctures, and isomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.1.

* `CylChart k z z' φ φ'`: a coordinate `φ` with `φ(z) = 0`, defined on the complement of `z'`, with the image `ℂ`, and `φ' = 1/φ`.
* **`CylChart.exists_mul`**: an isomorphism which maps `z, z'` to `w, w'` is the multiplication with a constant in such coordinates.
* `exists_cylChart`: they exist on every sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface

noncomputable section

namespace SFT

/-- An entire function `T` with `T(0) = 0`, without other zeros, for which `1/T(1/w)` has a derivative at `0` which is not `0`, is linear. -/
theorem linear_of_inv {T T' : ℂ → ℂ} (hT : Differentiable ℂ T) (hT0 : T 0 = 0) (hT' : DifferentiableAt ℂ T' 0) (hT'0 : T' 0 = 0) (hd : deriv T' 0 ≠ 0) (key : ∀ w, w ≠ 0 → T' w⁻¹ = (T w)⁻¹) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ w, T w = μ * w := by
  have hg : Differentiable ℂ (dslope T 0) := fun w => ((Complex.differentiableOn_dslope (s := univ) Filter.univ_mem).2 hT.differentiableOn).differentiableAt univ_mem
  have hlim : Tendsto (dslope T 0) (cocompact ℂ) (𝓝 (deriv T' 0)⁻¹) := by
    have h1 : Tendsto (fun w => (slope T' 0 w)⁻¹) (𝓝[≠] 0) (𝓝 (deriv T' 0)⁻¹) := (hasDerivAt_iff_tendsto_slope.1 hT'.hasDerivAt).inv₀ hd
    refine (h1.comp (Metric.cobounded_eq_cocompact (α := ℂ) ▸ Filter.tendsto_inv₀_cobounded')).congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with w hw
    have hw : w ≠ 0 := hw
    rw [comp_apply, dslope_of_ne _ hw, slope_def_field, slope_def_field, key w hw, hT'0, hT0, sub_zero, sub_zero, sub_zero, sub_zero]
    field_simp
  have hc : ∀ w, dslope T 0 w = (deriv T' 0)⁻¹ := fun w => hg.apply_eq_of_tendsto_cocompact w hlim
  refine ⟨(deriv T' 0)⁻¹, inv_ne_zero hd, fun w => ?_⟩
  by_cases hw : w = 0
  · rw [hw, hT0, mul_zero]
  · rw [← hc w, dslope_of_ne _ hw, slope_def_field, hT0, sub_zero, sub_zero, div_mul_cancel₀ _ hw]

/-- **Coordinates on a sphere with two punctures `z`, `z'`.** -/
structure CylChart {X : NodalSurface 0} (z z' : X.S) (φ φ' : OpenPartialHomeomorph X.S ℂ) : Prop where
  hol : P1soHolChart X φ
  hol' : P1soHolChart X φ'
  zero : φ z = 0
  zero' : φ' z' = 0
  source : φ.source = {z'}ᶜ
  source' : φ'.source = {z}ᶜ
  target : φ.target = univ
  target' : φ'.target = univ
  inv : ∀ w : ℂ, w ≠ 0 → φ'.symm w = φ.symm w⁻¹
  ne : z ≠ z'

namespace CylChart

variable {X Y : NodalSurface 0} {z z' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} {w w' : Y.S} {ψ ψ' : OpenPartialHomeomorph Y.S ℂ}

theorem symm (h : CylChart z z' φ φ') : CylChart z' z φ' φ :=
  ⟨h.hol', h.hol, h.zero', h.zero, h.source', h.source, h.target', h.target, fun w hw => by rw [h.inv _ (inv_ne_zero hw), inv_inv], h.ne.symm⟩

theorem mem (h : CylChart z z' φ φ') : z ∈ φ.source := by rw [h.source]; exact h.ne

theorem symm_zero (h : CylChart z z' φ φ') : φ.symm 0 = z := by rw [← h.zero]; exact φ.left_inv h.mem

theorem mem_target (h : CylChart z z' φ φ') (t : ℂ) : t ∈ φ.target := by rw [h.target]; trivial

theorem symm_ne (h : CylChart z z' φ φ') (t : ℂ) : φ.symm t ≠ z' := by
  have := φ.map_target (h.mem_target t)
  rwa [h.source] at this

theorem differentiable_trans (h : CylChart z z' φ φ') (h' : CylChart w w' ψ ψ') (g : X.Iso Y) (hg' : g.φ z' = w') : Differentiable ℂ fun t => ψ (g.φ (φ.symm t)) := fun t =>
  transition_differentiableAt h.hol h'.hol g (h.mem_target t) (by rw [h'.source]; exact fun e => h.symm_ne t (g.φ.injective (e.trans hg'.symm)))

/-- **Isomorphisms are multiplications with constants.** -/
theorem exists_mul (h : CylChart z z' φ φ') (h' : CylChart w w' ψ ψ') (g : X.Iso Y) (hg : g.φ z = w) (hg' : g.φ z' = w') : ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p ∈ φ.source, ψ (g.φ p) = μ * φ p := by
  have hs : ∀ t, g.φ (φ.symm t) ∈ ψ.source := fun t => by rw [h'.source]; exact fun e => h.symm_ne t (g.φ.injective (e.trans hg'.symm))
  have d1 := h.differentiable_trans h' g hg'
  have d2 := h.symm.differentiable_trans h'.symm g hg
  have hgs : g.symm.φ w = z := by rw [← hg]; exact g.symm_apply_apply z
  have hgs' : g.symm.φ w' = z' := by rw [← hg']; exact g.symm_apply_apply z'
  have d3 := h'.symm.differentiable_trans h.symm g.symm hgs
  have e2 : (fun t => ψ' (g.φ (φ'.symm t))) 0 = 0 := by
    change ψ' (g.φ (φ'.symm 0)) = 0
    rw [h.symm.symm_zero, hg', h'.zero']
  have hd : deriv (fun t => ψ' (g.φ (φ'.symm t))) 0 ≠ 0 := fun hd => by
    have a1 := (d2 0).hasDerivAt
    have a2 := (d3 0).hasDerivAt
    rw [← e2] at a2
    have a3 := a2.comp 0 a1
    have a4 : (fun t => φ' (g.symm.φ (ψ'.symm t))) ∘ (fun t => ψ' (g.φ (φ'.symm t))) = id := funext fun t => by
      have b1 : g.φ (φ'.symm t) ∈ ψ'.source := by rw [h'.source']; exact fun e => h.symm.symm_ne t (g.φ.injective (e.trans hg.symm))
      change φ' (g.symm.φ (ψ'.symm (ψ' (g.φ (φ'.symm t))))) = t
      rw [ψ'.left_inv b1, g.symm_apply_apply, φ'.right_inv (h.symm.mem_target t)]
    rw [a4, hd, mul_zero] at a3
    exact zero_ne_one (a3.unique (hasDerivAt_id 0))
  obtain ⟨μ, hμ, h1⟩ := linear_of_inv (T := fun t => ψ (g.φ (φ.symm t))) d1 (by rw [h.symm_zero, hg, h'.zero]) (d2 0) e2 hd fun t ht => by
    have b0 : ψ (g.φ (φ.symm t)) ≠ 0 := fun b => by
      have b1 : g.φ (φ.symm t) = w := by rw [← h'.symm_zero, ← b, ψ.left_inv (hs t)]
      have b2 : φ.symm t = z := g.φ.injective (b1.trans hg.symm)
      exact ht (by rw [← φ.right_inv (h.mem_target t), b2, h.zero])
    change ψ' (g.φ (φ'.symm t⁻¹)) = (ψ (g.φ (φ.symm t)))⁻¹
    rw [h.inv _ (inv_ne_zero ht), inv_inv]
    have b3 : g.φ (φ.symm t) = ψ'.symm (ψ (g.φ (φ.symm t)))⁻¹ := by rw [h'.inv _ (inv_ne_zero b0), inv_inv, ψ.left_inv (hs t)]
    conv_lhs => rw [b3]
    exact ψ'.right_inv (h'.symm.mem_target _)
  refine ⟨μ, hμ, fun p hp => ?_⟩
  have h2 : ψ (g.φ (φ.symm (φ p))) = μ * φ p := h1 (φ p)
  rwa [φ.left_inv hp] at h2

/-- The coordinates transported by an isomorphism. -/
theorem of_iso (h : CylChart w w' ψ ψ') (g : X.Iso Y) (hg : g.φ z = w) (hg' : g.φ z' = w') (hφ : P1soHolChart X φ) (hφ' : P1soHolChart X φ') (h1 : ∀ p, φ p = ψ (g.φ p)) (h2 : ∀ p, p ∈ φ.source ↔ g.φ p ∈ ψ.source)
    (h1' : ∀ p, φ' p = ψ' (g.φ p)) (h2' : ∀ p, p ∈ φ'.source ↔ g.φ p ∈ ψ'.source) : CylChart z z' φ φ' := by
  have key : ∀ {χ : OpenPartialHomeomorph X.S ℂ} {η : OpenPartialHomeomorph Y.S ℂ}, η.target = univ → (∀ p, χ p = η (g.φ p)) → (∀ p, p ∈ χ.source ↔ g.φ p ∈ η.source) →
      χ.target = univ ∧ ∀ t, χ.symm t = g.symm.φ (η.symm t) := fun {χ η} a1 a2 a3 => by
    have b1 : ∀ t, g.symm.φ (η.symm t) ∈ χ.source ∧ χ (g.symm.φ (η.symm t)) = t := fun t => by
      have ht : t ∈ η.target := by rw [a1]; trivial
      rw [a3, a2, g.apply_symm_apply]
      exact ⟨η.map_target ht, η.right_inv ht⟩
    refine ⟨eq_univ_of_forall fun t => ?_, fun t => ?_⟩
    · rw [← (b1 t).2]; exact χ.map_source (b1 t).1
    · conv_lhs => rw [← (b1 t).2]
      exact χ.left_inv (b1 t).1
  obtain ⟨c1, c2⟩ := key h.target h1 h2
  obtain ⟨c1', c2'⟩ := key h.target' h1' h2'
  refine ⟨hφ, hφ', by rw [h1, hg, h.zero], by rw [h1', hg', h.zero'], ?_, ?_, c1, c1', fun t ht => by rw [c2, c2', h.inv t ht], fun e => h.ne (by rw [← hg, ← hg', e])⟩
  · ext p; rw [h2, h.source, mem_compl_singleton_iff, mem_compl_singleton_iff, ← hg']; exact g.φ.injective.ne_iff
  · ext p; rw [h2', h.source', mem_compl_singleton_iff, mem_compl_singleton_iff, ← hg]; exact g.φ.injective.ne_iff

end CylChart

/-- **They exist on every sphere.** -/
theorem exists_cylChart {X : NodalSurface 0} [ConnectedSpace X.S] (hs : SimplyConnectedSpace X.S) {z z' : X.S} (hne : z ≠ z') : ∃ φ φ', CylChart z z' φ φ' := by
  have hu : connectedComponent z = univ := PreconnectedSpace.connectedComponent_eq_univ z
  have hs' : SimplyConnectedSpace (connectedComponent z) := ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ X.S)).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨φ, φ', h⟩ := NodedSurface.exists_cylCoord (X := NodedSurface.ofNodal X) (z := z) (z' := z') hs' (hu ▸ mem_univ z') hne
  have h1 : P1soHolChart X φ := p1jc_holChart (X := X) h.pos
  have h2 : P1soHolChart X φ' := p1jc_holChart (X := X) h.neg
  have hsrc : φ.source = {z'}ᶜ := by
    refine Eq.trans h.source ?_
    ext p
    refine ⟨fun hp => hp.2, fun hp => ⟨?_, hp⟩⟩
    change p ∈ connectedComponent z
    rw [hu]; trivial
  have hz : z ∈ φ.source := h.pos.1
  have hz0 : φ z = 0 := h.pos.2.1
  have hz' : z' ∈ φ'.source := h.neg.1
  have hz0' : φ' z' = 0 := h.neg.2.1
  have ht : ∀ t, t ∈ φ.target := fun t => by rw [h.target]; trivial
  have ht' : ∀ t, t ∈ φ'.target := fun t => by rw [h.target']; trivial
  refine ⟨φ, φ', h1, h2, hz0, hz0', hsrc, ?_, h.target, h.target', h.inv, hne⟩
  ext p
  refine ⟨fun hp e => ?_, fun hp => ?_⟩
  · obtain rfl : p = z := e
    have a0 : φ' p ≠ 0 := fun a => hne (φ'.injOn hp hz' (a.trans hz0'.symm))
    have a1 : p = φ.symm (φ' p)⁻¹ := by rw [← h.inv _ a0]; exact (φ'.left_inv hp).symm
    have a2 : φ p = (φ' p)⁻¹ := (congrArg φ a1).trans (φ.right_inv (ht _))
    exact inv_ne_zero a0 (a2.symm.trans hz0)
  · by_cases e : p = z'
    · rw [e]; exact hz'
    · have a1 : p ∈ φ.source := by rw [hsrc]; exact e
      have a0 : φ p ≠ 0 := fun a => hp (φ.injOn a1 hz (a.trans hz0.symm))
      have a2 : p = φ'.symm (φ p)⁻¹ := by rw [h.inv _ (inv_ne_zero a0), inv_inv]; exact (φ.left_inv a1).symm
      rw [a2]; exact φ'.map_target (ht' _)

end SFT
