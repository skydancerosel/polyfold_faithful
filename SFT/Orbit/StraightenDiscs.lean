import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Two disk systems at one interface: the change of the lower coordinate

The setting is the gluing of Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Appendix B: two disks with holomorphic coordinates `z`, `w` at the nodal
points are glued by `z w = a`.  The example: two spheres with the coordinates `z` and `w`, the nodal points `z = 0`, `w = 0`, and the marked points `1, ∞` on both.  The
first disk system has the coordinates `(z, w)`, the second one `(z, w/(1 + η w))`.  A point of the surface which is glued with the second system and the parameter `b` is a pair
`(z, w)` with `z w = b (1 + η w)`.

* `discChange_mul`: `(z, w) ↦ (φ z, w)`, `φ z = (z - bη)/(1 - bη)`, maps this surface to the surface glued with the first system and the parameter `a = b/(1 - bη)`.
* `discChange_one`, `discChange_ne`: `φ` preserves the marked points `1, ∞` of the lower sphere, and `φ z ≠ z` for all `z ≠ 1`, in particular `φ 0 ≠ 0`.
* `moebius_eq_self`: a Möbius transformation of the lower sphere which preserves `0`, `1`, `∞` is the identity.
* `lower_part_ne`: if `v` is injective, the lower parts `v` and `v ∘ φ` of one map on the glued surface have different values at every `z ≠ 1`, for every parameter `b ≠ 0`.
* `tendsto_discChange`: `φ z → z` for `b → 0`.

So the isomorphism of the glued surfaces is not the restriction of an isomorphism of the lower spheres with the special points `0, 1, ∞`.  The lower part of a map on the glued
surface, read on the lower sphere, depends on the disk system at the node, also far from the node; only in the limit `b → 0` the dependence disappears.
-/

open Filter Topology

namespace SFT

/-- The change of the lower coordinate for the disk systems `(z, w)` and `(z, w/(1 + η w))`. -/
noncomputable def discChange (η b z : ℂ) : ℂ := (z - b * η) / (1 - b * η)

/-- **The isomorphism of the glued surfaces**, the identity on the upper sphere. -/
theorem discChange_mul {η b z w : ℂ} (hz : z * w = b * (1 + η * w)) : discChange η b z * w = b / (1 - b * η) := by
  rw [discChange, div_mul_eq_mul_div]
  congr 1
  linear_combination hz

theorem discChange_one {η b : ℂ} (h : 1 - b * η ≠ 0) : discChange η b 1 = 1 := div_self h

/-- **The coordinate change is not the identity on the lower sphere.** -/
theorem discChange_ne {η b z : ℂ} (h : 1 - b * η ≠ 0) (hb : b * η ≠ 0) (hz : z ≠ 1) : discChange η b z ≠ z := by
  rw [discChange, Ne, div_eq_iff h, ← sub_eq_zero]
  have e : z - b * η - z * (1 - b * η) = b * η * (z - 1) := by ring
  rw [e]
  exact mul_ne_zero hb (sub_ne_zero.2 hz)

/-- A Möbius transformation `z ↦ (p z + q)/(r z + s)` which preserves `∞` (`r = 0`), `0` and `1` is the identity. -/
theorem moebius_eq_self {p q s : ℂ} (hs : s ≠ 0) (h0 : (p * 0 + q) / s = 0) (h1 : (p * 1 + q) / s = 1) (z : ℂ) : (p * z + q) / s = z := by
  have hq : q = 0 := by
    rcases div_eq_zero_iff.1 h0 with h | h
    · simpa using h
    · exact absurd h hs
  have hp : p = s := by simpa [hq] using (div_eq_iff hs).1 h1
  rw [hq, hp, add_zero, mul_div_cancel_left₀ _ hs]

/-- **The lower part of a map on the glued surface depends on the disk system**, at every point `z ≠ 1` of the lower sphere. -/
theorem lower_part_ne {X : Type*} {v : ℂ → X} (hv : Function.Injective v) {η b z : ℂ} (h : 1 - b * η ≠ 0) (hη : η ≠ 0) (hb : b ≠ 0) (hz : z ≠ 1) :
    v (discChange η b z) ≠ v z := fun e => discChange_ne h (mul_ne_zero hb hη) hz (hv e)

theorem tendsto_discChange (η z : ℂ) : Tendsto (fun b => discChange η b z) (𝓝 0) (𝓝 z) := by
  have h : ContinuousAt (fun b : ℂ => (z - b * η) / (1 - b * η)) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp
  simpa [ContinuousAt, discChange] using h

end SFT
