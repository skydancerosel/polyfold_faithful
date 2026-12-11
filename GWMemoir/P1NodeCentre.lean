import GWMemoir.P1NodeDom
import GWMemoir.P1Sm
import GWMemoir.P1NAreaPos

/-!
# The centres of the ghost-bubble charts of `Z_{0,3}(ℙ¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.2–1.4
(pp. 3–4) and Definition 3.1 (p. 63), for Theorem 1.12 with genus `0`, three marked points and
`Q = ℙ¹ = S²` (`omS2`, `jStd`): the stable maps of the boundary strata `D_{ij}`, a Möbius map on
the main sphere and a constant on the ghost sphere.

The stabilized domain is `twoSpheres`, main sphere first (`GWMemoir.P1NodeDom`).  For
`c = (c₀, c₁, c₂) ∈ Conf₃(S²)` the centre is

  `u_c = M_c ∘ u₀`,   `u₀ = (id on the main sphere, e₂ on the ghost)`   (`p1NFold`),

with `M_c` the Möbius map of `GWMemoir.P1Mob` (`M_c(eᵢ) = cᵢ`).  So the main marked point goes
to `c₀`, the stabilization point `σ = e₁` to `c₁`, and the node and the ghost sphere to `c₂`.
Every stable map of `D_{ij}` (a Möbius map `M` on the main sphere with `M(z_k) = p_k`,
`M(node) = p`, and the constant `p` on the ghost) is `u_c` for `c = (p_k, M(e₁), p)`; the value
`c₁` at the stabilization point is the remaining freedom of the centre.

All centres are obtained from the one map `u₀` by the composition with `M_c` on the target,
as for the smooth chart `M_p ∘ ex_id(ξ)` of `GWMemoir.P1Sm`; the constructions at `u₀` are
shared by all centres and by the three strata.

## What is formalized

* `p1NFold`, `p1NCentreU c`; `contMDiff_p1NCentreU`; `p1NCentreU_holo`: `u_c` is holomorphic on
  `twoSpheres`; `p1NCentreU_inj_main`: its differential is injective on the main sphere.
* **`p1NCentre4 c d`**: `(twoSpheres, u_c)` as a stable map of class `(3, d)` with four marked
  points, `d < 2π` (the stabilized centre).
* **`p1NCentre_area_pos`**: the area of `u_c` on the main sphere is positive (the map is
  holomorphic with injective differential, `p1na_area_pos_of_holo`).
* **`p1NCentre s c d`**: the centre of the stratum `s` as a stable map of class `(3, d)` with
  three marked points, `StableMap omS2 3 3 d`: the stabilization point is forgotten, the main
  sphere has two special points and positive area.
* `p1NCentre_marked_main`, `p1NCentre_marked_ghost`, `p1NCentre_node`: the values at the marked
  points and at the node; `p1NCentre_ev`: the evaluation map takes the value `c₀` at `z_{3-s}`
  and `c₂` at the other two marked points (a point of the big diagonal).
* `p1NCentre_eq_relabel`: the centres of the three strata are relabellings of one another.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-! ## 1. The maps -/

/-- **The map `u₀`**: the identity on the main sphere, the constant `e₂` on the ghost. -/
def p1NFold : S22 → S2 := Sum.elim id fun _ => pt 2

@[simp] lemma p1NFold_inl (y : S2) : p1NFold (Sum.inl y) = y := rfl

@[simp] lemma p1NFold_inr (y : S2) : p1NFold (Sum.inr y) = pt 2 := rfl

theorem contMDiff_p1NFold : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ p1NFold :=
  ContMDiff.sumElim contMDiff_id contMDiff_const

/-- **The centre `u_c = M_c ∘ u₀`**: the Möbius map `M_c` on the main sphere, the constant
`c₂ = M_c(e₂)` on the ghost. -/
def p1NCentreU (c : p1Conf3) : S22 → S2 := p1Mob c ∘ p1NFold

@[simp] lemma p1NCentreU_inl (c : p1Conf3) (y : S2) : p1NCentreU c (Sum.inl y) = p1Mob c y := rfl

@[simp] lemma p1NCentreU_inr (c : p1Conf3) (y : S2) :
    p1NCentreU c (Sum.inr y) = p1Pt c 2 := p1Mob_eval c 2

theorem contMDiff_p1NCentreU (c : p1Conf3) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1NCentreU c) :=
  (contMDiff_p1Mob_left c).comp contMDiff_p1NFold

lemma p1NCentreU_comp_inl (c : p1Conf3) : p1NCentreU c ∘ Sum.inl = p1Mob c := rfl

lemma p1NCentreU_comp_inr (c : p1Conf3) :
    p1NCentreU c ∘ Sum.inr = fun _ : S2 => p1Mob c (pt 2) := rfl

/-- **`u_c` is holomorphic** on `twoSpheres`. -/
theorem p1NCentreU_holo (c : p1Conf3) (x : S22) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NCentreU c) x (twoSpheres.j.J x v) =
      jStdMap (p1NCentreU c x) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NCentreU c) x v) := by
  rcases x with y | y
  · rw [mfderiv_inl, p1NCentreU_comp_inl]
    exact (p1Mob_holo c y v).symm
  · rw [mfderiv_inr, p1NCentreU_comp_inr, mfderiv_const]
    exact (map_zero (jStdMap (p1NCentreU c (Sum.inr y)))).symm

/-- The differential of `M_c` is injective. -/
theorem p1Mob_mfderiv_ne (c : p1Conf3) (y : S2) {v : E2} (hv : v ≠ 0) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob c) y v ≠ 0 := fun h => hv (by
  have e := (p1MobAut c).dψ_d y v
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobInv c) (p1Mob c y)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob c) y v) = v at e
  rw [h, map_zero] at e
  exact e.symm)

/-- **The differential of `u_c` is injective on the main sphere.** -/
theorem p1NCentreU_inj_main (c : p1Conf3) (y : S2) {v : E2} (hv : v ≠ 0) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NCentreU c) (Sum.inl y) v ≠ 0 := by
  rw [mfderiv_inl, p1NCentreU_comp_inl]
  exact p1Mob_mfderiv_ne c y hv

/-! ## 2. The stabilized centre -/

/-- **The stabilized centre** `(twoSpheres, u_c)`, a stable map of class `(3, d)` with four
marked points (`d < 2π`): `u_c` is smooth, hence of class `(3, d)` at the nodal points and
`H³_loc` elsewhere; it is holomorphic, hence of area `≥ 0`; each component of `twoSpheres`
carries three special points. -/
def p1NCentre4 (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi) : StableMap omS2 4 3 d where
  dom := twoSpheres
  u := p1NCentreU c
  continuous := (contMDiff_p1NCentreU c).continuous
  nodal := (nodeQ_regular_twoSpheres (contMDiff_p1NCentreU c) 3 hd).1
  regular x _ := nodeQ_isHlocNear twoSpheres twoSpheres_target (contMDiff_p1NCentreU c) 3 x
  matching x y h := by
    have h' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := h
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [p1NCentreU_inl, p1NCentreU_inr, p1Mob_eval]
    · rw [p1NCentreU_inl, p1NCentreU_inr, p1Mob_eval]
  area_nonneg := p1sm_area_nonneg_of_holo twoSpheres (p1NCentreU c) (p1NCentreU_holo c)
  stable x h := absurd h (twoSpheres_not_unstable x)

@[simp] lemma p1NCentre4_u (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi) :
    (p1NCentre4 c d hd).u = p1NCentreU c := rfl

lemma p1NCentre4_dom (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi) :
    (p1NCentre4 c d hd).dom = twoSpheres := rfl

/-- **The area of the centre on the main sphere is positive**: `u_c` is smooth and holomorphic
with injective differential there. -/
theorem p1NCentre_area_pos (c : p1Conf3) (y : S2) :
    0 < twoSpheres.area omS2 (p1NCentreU c) (Sum.inl y) :=
  p1na_area_pos_of_holo twoSpheres (p1NCentreU c) (Sum.inl y)
    (fun z _ => ((contMDiff_p1NCentreU c) z).of_le (by simp))
    (fun z _ v => p1NCentreU_holo c z v)
    ⟨Sum.inl y, mem_connectedComponent, fun v hv => p1NCentreU_inj_main c y hv⟩

/-- The area of the centre on the ghost sphere vanishes: the map is constant there. -/
theorem p1NCentre_area_ghost (c : p1Conf3) (y : S2) :
    0 ≤ twoSpheres.area omS2 (p1NCentreU c) (Sum.inr y) :=
  p1sm_area_nonneg_of_holo twoSpheres (p1NCentreU c) (p1NCentreU_holo c) _

/-! ## 3. The centres of the three strata -/

/-- **The centre of the stratum `s`**, a stable map of class `(3, d)` with three marked points
(`d < 2π`): the stabilized centre with the stabilization point forgotten.  The ghost sphere is
stable; the main sphere carries two special points and positive area. -/
def p1NCentre (s : Fin 3) (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi) : StableMap omS2 3 3 d :=
  (p1NCentre4 c d hd).forgetMarked (p1NLab s) fun x h => by
    rcases x with y | y
    · exact p1NCentre_area_pos c y
    · exact absurd h (p1NDom0_not_unstable_inr s y)

lemma p1NCentre_dom (s : Fin 3) (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi) :
    (p1NCentre s c d hd).dom = p1NDom0 s := rfl

@[simp] lemma p1NCentre_u (s : Fin 3) (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi) :
    (p1NCentre s c d hd).u = p1NCentreU c := rfl

/-- The marked point on the main sphere goes to `c₀`. -/
theorem p1NCentre_marked_main (s : Fin 3) (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi) :
    (p1NCentre s c d hd).u ((p1NCentre s c d hd).dom.marked (p1NMain s)) = p1Pt c 0 := by
  change p1NCentreU c ((p1NDom0 s).marked (p1NMain s)) = _
  rw [p1NDom0_marked_main, p1NCentreU_inl, p1Mob_eval]

/-- The marked points on the ghost sphere go to `c₂`. -/
theorem p1NCentre_marked_ghost (s : Fin 3) (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi)
    (i : Fin 2) :
    (p1NCentre s c d hd).u ((p1NCentre s c d hd).dom.marked (p1NGhost s i)) = p1Pt c 2 := by
  change p1NCentreU c ((p1NDom0 s).marked (p1NGhost s i)) = _
  fin_cases i
  · exact (congrArg _ (p1NDom0_marked_ghost0 s)).trans (p1NCentreU_inr c _)
  · exact (congrArg _ (p1NDom0_marked_ghost1 s)).trans (p1NCentreU_inr c _)

/-- The nodal points go to `c₂`; the stabilization point `e₁` of the main sphere goes to `c₁`. -/
theorem p1NCentre_node (c : p1Conf3) :
    p1NCentreU c (Sum.inl (pt 2)) = p1Pt c 2 ∧ p1NCentreU c (Sum.inr (pt 2)) = p1Pt c 2 ∧
      p1NCentreU c (Sum.inl (pt 1)) = p1Pt c 1 :=
  ⟨p1Mob_eval c 2, p1NCentreU_inr c _, p1Mob_eval c 1⟩

/-- **The evaluation at the centre**: `c₀` at the marked point of the main sphere and `c₂` at
the other two marked points. -/
theorem p1NCentre_ev (s : Fin 3) (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi) (i : Fin 3) :
    (p1NCentre s c d hd).u ((p1NCentre s c d hd).dom.marked i) =
      if i = p1NMain s then p1Pt c 0 else p1Pt c 2 := by
  by_cases hi : i = p1NMain s
  · rw [if_pos hi, hi]; exact p1NCentre_marked_main s c d hd
  · rw [if_neg hi]
    have h : i = p1NGhost s 0 ∨ i = p1NGhost s 1 := by
      fin_cases s <;> fin_cases i <;> simp [p1NMain, p1NGhost] at hi ⊢
    rcases h with rfl | rfl
    · exact p1NCentre_marked_ghost s c d hd 0
    · exact p1NCentre_marked_ghost s c d hd 1

/-- **The centres of the three strata are relabellings of the centre of `12|3`.** -/
theorem p1NCentre_eq_relabel (s : Fin 3) (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi) :
    (p1NCentre s c d hd).dom = ((p1NCentre 0 c d hd).dom).relabelMarked (p1NPerm s) ∧
      (p1NCentre s c d hd).u = (p1NCentre 0 c d hd).u :=
  ⟨p1NDom0_eq_relabel s, rfl⟩

/-- Every stable map of the stratum is a centre: a Möbius map `M_{c'}` on the main sphere with
the constant `M_{c'}(e₂)` on the ghost is `u_{c'}`, for any `c' ∈ Conf₃`. -/
theorem p1NCentreU_eq (c : p1Conf3) :
    p1NCentreU c = Sum.elim (p1Mob c) fun _ => p1Mob c (pt 2) := by
  funext x; rcases x with y | y <;> rfl

end GWMemoir
