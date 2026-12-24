import SFT.Building.Building
import SFT.Building.ClassCongr
import SFT.Building.SphereSurface

/-!
# Change of the map of a building on components without punctures and nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1 and 3.2.

**`BuildingData.IsBuilding.withU`**: let `W` be an open and closed set without punctures and nodal points, whose components are stable. If the map
`u` of a building is replaced on `W` by a smooth map `u'` with `u'*ω = 0`, the result is a building. This gives examples of buildings in which `u`
is an immersion at some points of a component which is not a trivial cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {X : NodedSurface}

namespace BuildingData

/-- The data with another map to `Q`. -/
def withU (B : BuildingData H X) (u' : X.S → Q) : BuildingData H X := { B with u := u' }

variable {B : BuildingData H X} {u' : X.S → Q} {W : Set X.S}

theorem punct_withU : (B.withU u').punct = B.punct := rfl

theorem not_isTrivialCyl_of_clopen (hW : IsClopen W) (hWp : ∀ x ∈ W, x ∉ B.punct) {x : X.S} (hx : x ∈ W) : ¬ B.IsTrivialCyl x := by
  rintro ⟨-, z, hz, z', -, -, h, -⟩
  have h1 : z ∈ connectedComponent x := (h.symm.subset (mem_insert z {z'})).2
  exact hWp z (hW.connectedComponent_subset hx h1) (Or.inl hz)

theorem isTrivialCyl_withU (hW : IsClopen W) (heq : ∀ x ∉ W, u' x = B.u x) {x : X.S} (hx : x ∉ W) :
    (B.withU u').IsTrivialCyl x ↔ B.IsTrivialCyl x := by
  have h1 : ∀ y ∈ connectedComponent x, u' y = B.u y := fun y hy => heq y (hW.compl.connectedComponent_subset hx hy)
  have key : ∀ (B₁ B₂ : BuildingData H X) (_ : B₁.special = B₂.special) (_ : B₁.posAll = B₂.posAll) (_ : B₁.negAll = B₂.negAll)
      (_ : B₁.orbit = B₂.orbit) (_ : ∀ y ∈ connectedComponent x, B₁.u y = B₂.u y), B₁.IsTrivialCyl x → B₂.IsTrivialCyl x := by
    rintro B₁ B₂ e1 e2 e3 e4 e5 ⟨h0, z, hz, z', hz', hne, hs, ho, P, hP, γ, hγ, g, h, θ, θ', t1, t2, t3, t4, t5⟩
    exact ⟨h0, z, e2 ▸ hz, z', e3 ▸ hz', hne, e1 ▸ hs, e4 ▸ ho, P, e4 ▸ hP, γ, hγ, g, h, θ, θ', t1, t2, t3,
      fun p => (t4 p).trans (e5 _ (g p).2.1), t5⟩
  exact ⟨key _ _ rfl rfl rfl rfl h1, key _ _ rfl rfl rfl rfl fun y hy => (h1 y hy).symm⟩

/-- **Change of the map on components without punctures and nodes.** -/
theorem IsBuilding.withU {k : ℕ} {δ : OrbitsStar H → ℝ} (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o) (hW : IsClopen W)
    (hWp : ∀ x ∈ W, x ∉ B.punct ∧ x ∉ X.nodalPts) (heq : ∀ x ∉ W, u' x = B.u x) (hsm : ∀ x ∈ W, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u' x)
    (hom : ∀ x ∈ W, pullOm H.om u' x = 0) (hst : ∀ x ∈ W, ¬ B.IsUnstable x) : (B.withU u').IsBuilding k δ := by
  have hnear : ∀ x ∉ W, ∀ᶠ y in 𝓝 x, u' y = B.u y := fun x hx => mem_of_superset (hW.compl.isOpen.mem_nhds hx) fun y hy => heq y hy
  have hpW : ∀ x ∈ B.punct, x ∉ W := fun x hx hx' => (hWp x hx').1 hx
  have harea : ∀ x ∉ W, (B.withU u').area x = B.area x := fun x hx =>
    congrArg X.surfaceIntegral (funext fun y => by
      by_cases hy : y ∈ connectedComponent x
      · rw [indicator_of_mem hy, indicator_of_mem hy]
        exact pullOm_congr (hnear y (hW.compl.connectedComponent_subset hx hy))
      · rw [indicator_of_notMem hy, indicator_of_notMem hy])
  have harea' : ∀ x ∈ W, (B.withU u').area x = 0 := fun x hx => by
    have h1 : (B.withU u').area x = X.surfaceIntegral fun _ => 0 := congrArg X.surfaceIntegral (funext fun y => by
      by_cases hy : y ∈ connectedComponent x
      · rw [indicator_of_mem hy]; exact hom y (hW.connectedComponent_subset hx hy)
      · rw [indicator_of_notMem hy])
    rw [h1]
    simp [NodedSurface.surfaceIntegral, NodedSurface.chartIntegral]
  have hreg : ∀ x ∈ W, X.IsHlocNear (F := E) k u' x := fun x hx =>
    isHlocNear_of_contMDiffAt hk (mem_of_superset (hW.isOpen.mem_nhds hx) fun y hy => hsm y hy)
  constructor
  case finite_neg => exact h.finite_neg
  case finite_mark => exact h.finite_mark
  case finite_pos => exact h.finite_pos
  case neg_mark => exact h.neg_mark
  case neg_pos => exact h.neg_pos
  case mark_pos => exact h.mark_pos
  case free_nodal => exact h.free_nodal
  case floor_const => exact h.floor_const
  case floor_le => exact h.floor_le
  case floor_node => exact h.floor_node
  case floor_neg => exact h.floor_neg
  case floor_pos => exact h.floor_pos
  case orbit_none => exact h.orbit_none
  case orbit_iface => exact h.orbit_iface
  case continuousOn_a => exact h.continuousOn_a
  case continuousOn_u =>
    intro x hx
    by_cases hxW : x ∈ W
    · exact (hsm x hxW).continuousAt.continuousWithinAt
    · exact (h.continuousOn_u x hx).congr_of_eventuallyEq (nhdsWithin_le_nhds (hnear x hxW)) (heq x hxW)
  case regular =>
    intro x hx hx'
    refine ⟨(h.regular x hx hx').1, ?_⟩
    by_cases hxW : x ∈ W
    · exact hreg x hxW
    · refine NodedSurface.IsHlocNear.congr_near ?_ (h.regular x hx hx').2 (hnear x hxW)
      exact mem_of_superset (h.finite_punct.isClosed.isOpen_compl.mem_nhds hx) fun y hy =>
        h.continuousOn_u.continuousAt (h.finite_punct.isClosed.isOpen_compl.mem_nhds hy)
  case nodal =>
    intro x y hxy
    obtain ⟨h1, h2, h3, h4⟩ := h.nodal x y hxy
    have hx : x ∉ W := fun h5 => (hWp x h5).2 ⟨_, hxy.1, Sym2.mem_mk_left _ _⟩
    have hy : y ∉ W := fun h5 => (hWp y h5).2 ⟨_, hxy.1, Sym2.mem_mk_right _ _⟩
    exact ⟨h1, h2.congr_near (hδ _) (hnear x hx), h3, (heq x hx).trans (h4.trans (heq y hy).symm)⟩
  case end_pos =>
    exact fun z hz P hP => (h.end_pos z hz P hP).congr (hδ _) (Eventually.of_forall fun _ => rfl)
      (nhdsWithin_le_nhds (hnear z (hpW z (Or.inl hz))))
  case end_neg =>
    exact fun z hz P hP => (h.end_neg z hz P hP).congr (hδ _) (Eventually.of_forall fun _ => rfl)
      (nhdsWithin_le_nhds (hnear z (hpW z (Or.inr hz))))
  case angle_iface => exact h.angle_iface
  case angle_empty => exact h.angle_empty
  case angle_match =>
    intro z z' v hv
    have hi : B.IsIface z z' := by
      by_contra h1
      exact absurd ((h.angle_empty z z' h1).subset hv) (notMem_empty v)
    obtain ⟨q, h1, h2⟩ := h.angle_match z z' v hv
    exact ⟨q, h1.congr_near (nhdsWithin_le_nhds (hnear z (hpW z (Or.inl (Or.inr ⟨_, hi⟩))))),
      h2.congr_near (nhdsWithin_le_nhds (hnear z' (hpW z' (Or.inr (Or.inr ⟨_, hi⟩)))))⟩
  case area_nonneg =>
    intro x
    by_cases hx : x ∈ W
    · exact (harea' x hx).ge
    · rw [harea x hx]; exact h.area_nonneg x
  case stable =>
    intro x h1 h2
    by_cases hx : x ∈ W
    · exact absurd h2 (hst x hx)
    · rw [harea x hx]
      exact h.stable x (fun h3 => h1 ((isTrivialCyl_withU hW heq hx).2 h3)) h2
  case nontrivial =>
    intro i hi
    obtain ⟨x, h1, h2⟩ := h.nontrivial i hi
    refine ⟨x, h1, ?_⟩
    by_cases hx : x ∈ W
    · exact not_isTrivialCyl_of_clopen (B := B.withU u') hW (fun y hy => (hWp y hy).1) hx
    · exact fun h3 => h2 ((isTrivialCyl_withU hW heq hx).1 h3)

end BuildingData

end SFT
