import SFT.MarkedInvariance.UnionMeasure

/-!
# Maps with several values, composed with a continuous map

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3.

* **`IsContMultiAt.map`**: if `m` is a map with several values which is continuous at `x₀`, and `G(x, y)` is continuous at `(x₀, y)` for all values `y` of `m` at `x₀`, then `x ↦ {G(x, y) : y ∈ m(x)}` is continuous at `x₀`.
* `IsContMultiAt.comp`: the composition with a map which is continuous at a point.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Filter Topology

namespace SFT

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {m : X → Multiset Y} {x₀ : X}

/-- **The values `G(x, y)`, `y ∈ m(x)`, depend continuously on `x`** at `x₀`, if `m` does and `G` is continuous at `(x₀, y)` for all `y ∈ m(x₀)`. -/
theorem IsContMultiAt.map (h : IsContMultiAt m x₀) {G : X → Y → Z} (hG : ∀ y ∈ m x₀, ContinuousAt (Function.uncurry G) (x₀, y)) : IsContMultiAt (fun x => (m x).map (G x)) x₀ := fun N hN => by
  classical
  have h1 : ∀ y ∈ m x₀, ∃ V ∈ 𝓝 x₀, ∃ W ∈ 𝓝 y, ∀ x ∈ V, ∀ y' ∈ W, G x y' ∈ N (G x₀ y) := fun y hy => by
    have h2 := (hG y hy).eventually_mem (hN _ (Multiset.mem_map_of_mem _ hy))
    rw [nhds_prod_eq] at h2
    obtain ⟨V, hV, W, hW, h3⟩ := mem_prod_iff.1 h2
    exact ⟨V, hV, W, hW, fun x hx y' hy' => h3 (mk_mem_prod hx hy')⟩
  choose! V hV W hW hVW using h1
  have h2 : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ m x₀, x ∈ V y :=
    ((Filter.eventually_all_finset (m x₀).toFinset).2 fun y hy => hV y (Multiset.mem_toFinset.1 hy)).mono fun x hx y hy => hx y (Multiset.mem_toFinset.2 hy)
  filter_upwards [h W hW, h2] with x hx hx'
  rw [Multiset.rel_map]
  exact hx.mono fun y hy y' _ hyy' => hVW y hy x (hx' y hy) y' hyy'

/-- The composition with a map which is continuous at a point. -/
theorem IsContMultiAt.comp {T : Type*} [TopologicalSpace T] {g : T → X} {t₀ : T} (h : IsContMultiAt m (g t₀)) (hg : ContinuousAt g t₀) : IsContMultiAt (fun t => m (g t)) t₀ := fun N hN =>
  hg.eventually (h N hN)

end SFT
