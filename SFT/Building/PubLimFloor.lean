import SFT.Building.PubDegInput
import SFT.Building.PubBuilding

/-!
# Floors, signs and special points of a convergent sequence

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.3 and 10.2.

* `PubMap.exists_shadow`: near each point of the neighbourhood of a neck there are points `φ(q)` with `q` in the small discs.
* `PubLim.floor_nbhd`: the floor on the neighbourhood of a neck; `PubLim.Deg.floor_near`.
* `PubLim.pt_iface`: an interface of `B_n` comes from an interface of `B`, in the same order.
* `PubLim.Deg.punct_near`: the punctures of `B_n` converge to punctures of `B` with the same sign.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {H : StableHamiltonian E Q m}

section One

variable {X Z : NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal X)} {B' : BuildingData H (NodedSurface.ofNodal Z)} {χ : X.S → OpenPartialHomeomorph X.S ℂ} {r : X.S → X.S → Circle} {φ : X.S → Z.S}
  {gl : X.S → X.S → Prop} {Γ : X.S → X.S → Circle → Z.S} {pt : X.S → Z.S} {𝒟 : SmallDiskStructure X} {F : Set X.S} {l : SphereScale}

/-- The floor is constant on the discs. -/
theorem WideDisks.floor_pt (w : WideDisks χ 𝒟 F l) {fl : X.S → ℕ} (hfl : IsLocallyConstant fl) (x : General.nodalPts X) {z : ℂ} (hz : ‖z‖ ≤ 16) : fl (𝒟.pt x z) = fl x.1 := by
  have h1 : IsPreconnected (𝒟.pt x '' closedBall 0 16) := (convex_closedBall (0 : ℂ) 16).isPreconnected.image _ ((𝒟.chart x).continuousOn_symm.mono (w.target x))
  exact hfl.apply_eq_of_isPreconnected h1 (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz)) ⟨0, by simp, WideDisks.pt_zero x⟩

namespace PubMap

variable (h : PubMap (Z := NodedSurface.ofNodal Z) B B' χ r φ gl Γ pt) (w : WideDisks χ 𝒟 F l)
include h w

/-- A point on a limit circle is near points `φ(z)`, `z` small. -/
theorem exists_near_limC {x : General.nodalPts X} {t : Z.S} (ht : t ∈ range (limC gl Γ pt x)) {V : Set Z.S} (hV : V ∈ 𝓝 t) {κ : ℝ} (hκ : 0 < κ) : ∃ z, 0 < ‖z‖ ∧ ‖z‖ < κ ∧ φ (𝒟.pt x z) ∈ V := by
  obtain ⟨θ, rfl⟩ := ht
  have h1 := (h.rayLim w x θ).eventually hV
  have h2 : ∀ᶠ p : ℝ × Circle in 𝓝[>] 0 ×ˢ 𝓝 θ, 0 < p.1 ∧ p.1 < κ := tendsto_fst.eventually (Ioo_mem_nhdsGT hκ)
  obtain ⟨p, h3, h4⟩ := (h1.and h2).exists
  have h5 : ‖(p.1 : ℂ) * (p.2 : ℂ)‖ = p.1 := by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h4.1.le]
  exact ⟨_, h5.symm ▸ h4.1, h5.symm ▸ h4.2, h3⟩

/-- **Near each point of the neighbourhood of a neck there are points `φ(q)`**, with `q` in the small discs. -/
theorem exists_shadow {x : General.nodalPts X} {κ : ℝ} (hκ : 0 < κ) {t : Z.S} (ht : t ∈ nbhd φ gl Γ pt 𝒟 x κ) {V : Set Z.S} (hV : V ∈ 𝓝 t) :
    ∃ y : General.nodalPts X, (y = x ∨ (gl x.1 (partner x).1 ∧ y = partner x)) ∧ ∃ z, 0 < ‖z‖ ∧ ‖z‖ < κ ∧ φ (𝒟.pt y z) ∈ V := by
  rcases ht with ⟨z, hz, rfl⟩ | ht | ⟨hg, z, hz, rfl⟩
  · exact ⟨x, Or.inl rfl, z, hz.1, hz.2, mem_of_mem_nhds hV⟩
  · exact ⟨x, Or.inl rfl, h.exists_near_limC w ht hV hκ⟩
  · exact ⟨partner x, Or.inr ⟨hg, rfl⟩, z, hz.1, hz.2, mem_of_mem_nhds hV⟩

variable {g : ℕ → ℕ} (hg : ∀ q ∉ General.nodalPts X, B'.floor (φ q) = g (B.floor q)) (hB : IsLocallyConstant B.floor) (hB' : IsLocallyConstant B'.floor)
include hg hB hB'

theorem floor_limC {x : General.nodalPts X} {t : Z.S} (ht : t ∈ range (limC gl Γ pt x)) : B'.floor t = g (B.floor x.1) := by
  have h1 : {s | B'.floor s = B'.floor t} ∈ 𝓝 t := (hB'.isOpen_fiber _).mem_nhds rfl
  obtain ⟨z, a1, a2, a3⟩ := h.exists_near_limC w ht h1 one_pos
  rw [← show B'.floor (φ (𝒟.pt x z)) = B'.floor t from a3, hg _ (w.notMem_nodal a1 (by linarith)), w.floor_pt hB x (by linarith)]

theorem g_eq_of_gl {x : General.nodalPts X} (hx : gl x.1 (partner x).1) : g (B.floor (partner x).1) = g (B.floor x.1) := by
  have h1 : limC gl Γ pt x 1 ∈ range (limC gl Γ pt (partner x)) := by rw [h.range_partner hx]; exact mem_range_self _
  rw [← h.floor_limC w hg hB hB' h1, h.floor_limC w hg hB hB' (mem_range_self _)]

/-- **The floor on the neighbourhood of a neck.** -/
theorem floor_nbhd {x : General.nodalPts X} {κ : ℝ} (hκ1 : κ ≤ 16) {t : Z.S} (ht : t ∈ nbhd φ gl Γ pt 𝒟 x κ) : B'.floor t = g (B.floor x.1) := by
  rcases ht with ⟨z, hz, rfl⟩ | ht | ⟨hx, z, hz, rfl⟩
  · show B'.floor (φ (𝒟.pt x z)) = _
    rw [hg _ (w.notMem_nodal hz.1 (hz.2.le.trans hκ1)), w.floor_pt hB x (hz.2.le.trans hκ1)]
  · exact h.floor_limC w hg hB hB' ht
  · show B'.floor (φ (𝒟.pt (partner x) z)) = _
    rw [hg _ (w.notMem_nodal hz.1 (hz.2.le.trans hκ1)), w.floor_pt hB _ (hz.2.le.trans hκ1), h.g_eq_of_gl w hg hB hB' hx]

theorem floor_pt {x : General.nodalPts X} (hx : ¬ gl x.1 (partner x).1) : B'.floor (pt x.1) = g (B.floor x.1) := h.floor_limC w hg hB hB' (by rw [limC_of_not hx]; exact ⟨1, rfl⟩)

/-- **An interface of `B'` comes from an interface of `B`**, in the same order. -/
theorem iface_of (hm : ∀ i j, i ≤ j → g i ≤ g j) (hBn : ∀ x y, s(x, y) ∈ X.nodes → B.floor x = B.floor y ∨ B.IsIface x y ∨ B.IsIface y x) {t s' : Z.S} (hi : B'.IsIface t s') :
    ∃ x : General.nodalPts X, ¬ gl x.1 (partner x).1 ∧ pt x.1 = t ∧ pt (partner x).1 = s' ∧ B.IsIface x.1 (partner x).1 := by
  obtain ⟨a, b, hab, hgl, he⟩ := (h.nodes_iff _).1 hi.1
  have key : ∃ x : General.nodalPts X, ¬ gl x.1 (partner x).1 ∧ pt x.1 = t ∧ pt (partner x).1 = s' := by
    have h1 : ∀ a b, s(a, b) ∈ X.nodes → ∃ x' : General.nodalPts X, x'.1 = a ∧ (partner x').1 = b := fun a b h => PubLim.exists_nodalPair h
    rcases Sym2.eq_iff.1 he with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · obtain ⟨x, rfl, rfl⟩ := h1 a b hab
      exact ⟨x, hgl, h2.symm, h3.symm⟩
    · obtain ⟨x, rfl, rfl⟩ := h1 b a (Sym2.eq_swap (a := a) (b := b) ▸ hab)
      exact ⟨x, fun h' => hgl (h.gl_symm _ _ h'), h2.symm, h3.symm⟩
  obtain ⟨x, h1, rfl, rfl⟩ := key
  refine ⟨x, h1, rfl, rfl, ?_⟩
  have h2 : B'.floor (pt (partner x).1) = B'.floor (pt x.1) + 1 := hi.2
  rw [h.floor_pt w hg hB hB' h1, h.floor_pt w hg hB hB' (x := partner x) (by rw [partner_partner]; exact fun h' => h1 (h.gl_symm _ _ h'))] at h2
  rcases hBn _ _ (pair_mem x) with h3 | h3 | h3
  · rw [h3] at h2; omega
  · exact h3
  · have := hm (B.floor (partner x).1) (B.floor x.1) (by have := h3.2; omega); omega

end PubMap

end One

end SFT
