import GWMemoir.P1NodeSplice

/-!
# The maps of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definition 3.9,
p. 70: the family `(a, η) ↦ (S_a, ⊕_a exp_u(η))` of a good uniformizer) for Theorem 1.12 with
genus `0`, three marked points and `Q = ℙ¹ = S²`, at the centres `u_c = M_c ∘ u₀` of the strata
`D_{ij}` (`GWMemoir.P1NodeCentre`).

## The maps

Let `L` be a local addition on `S²` and `η` a section along `u₀ = (id, e₂)`.

* `p1NPre L η = exp_{u₀}(η) : twoSpheres → S²`, `y ↦ ex(u₀(y), η(y))`;
* **`p1NMap0 c L η = M_c ∘ exp_{u₀}(η)`**, the map over the gluing parameter `a = 0`;
* `p1NGl β a W : S² → S²`, the glued map `⊕_a W` on the sphere model of `S_a`
  (`GWMemoir.NodeSaSphere`): `W` on the part of the main sphere outside the neck, and in the
  neck the convex combination `β φ(W(z)) + (1 - β) φ(W(z'))` of Theorem 2.49 read in the chart
  `φ` of `S²` at `e₂` (`nodeSec_G`);
* **`p1NMapSa c L β a η = M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹`**, the map over `a ≠ 0`, on the sphere
  model of `S_a`.

The chart of the stratum `s` at the centre `u_c` is
`(a, η) ↦ (p1NDom0 s, p1NMap0 c L η)` for `a = 0` and `(p1NDomSa s a, p1NMapSa c L β a η)` for
`a ≠ 0`, `(a, η)` in the retract `O` of `GWMemoir.P1NodeSplice`; `p1NEta x` is the section
represented by a point `x` of `E_{u₀}`.  All centres and all three strata use the same `O`.

## The objects, from named inputs

* `P1NReg0 d u`: `u : twoSpheres → S²` is continuous, of class `(3, d)` at the nodal points,
  of class `H³_loc` elsewhere, with matching values at the node; `P1NArea0 u`: the area of `u`
  is positive on the main sphere and `≥ 0` on the ghost sphere.  **`p1NObj0 s d u`**: the stable
  map `(p1NDom0 s, u)` with three marked points from these.  They hold at the centre
  (`p1NReg0_centre`, `p1NArea0_centre`), and `p1NObj0` is then `p1NCentre` (`p1NObj0_centre`).
* `P1NRegSa a u`: `u : S² → S²` is continuous and of class `H³_loc` on the sphere model of
  `S_a`; `P1NAreaSa a u`: its area is `≥ 0`.  **`p1NObjSa s a d u`**: the stable map
  `(p1NDomSa s a, u)` from these; the domain is stable.

## The local addition

`P1NAffine L ρ`: on the disc `|φ| < ρ` around `e₂`, `L` is the addition of the chart `φ` at
`e₂`, `φ(ex(x, v)) = φ(x) + Γ_{x → e₂} v` for `|Γ v| < ρ`.  With such an `L` the map
`exp_{u₀}(η)` reads `φ ∘ u₀ + ζ` near the node, `ζ = Γ η` the section along the constant map of
`GWMemoir.P1NodeSec`, so the convex combination in the neck is the one of Theorem 2.49 on
`ζ`.  A local addition with this property is obtained from any local addition `ex₀` by
`ex(x, v) = N((1 - χ(x)) ex₀(x, v) + χ(x) φ⁻¹(φ(x) + Γ v))`, `N` the radial projection of
`ℝ³ ∖ 0` to `S²` and `χ` a cut-off equal to `1` near `e₂`; it is not constructed in this file.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The maps -/

/-- **`L` is the addition of the chart at `e₂` on the disc `|φ| < ρ`.** -/
def P1NAffine (L : LocalAddition E2 S2) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ (x : S2) (v : E2), x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source →
    ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) x‖ < ρ →
    ‖tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x v‖ < ρ →
      (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ L.O ∧
      L.ex ⟨x, v⟩ ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∧
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (L.ex ⟨x, v⟩) =
        extChartAt 𝓘(ℝ, E2) (pt 2 : S2) x + tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x v

variable (L : LocalAddition E2 S2)

/-- **`exp_{u₀}(η)`**: `y ↦ ex(u₀(y), η(y))`. -/
def p1NPre (η : Section E2 twoSpheres) : twoSpheres.S → S2 :=
  fun y => L.ex ⟨p1NFold y, η y⟩

@[simp] lemma p1NPre_zero : p1NPre L 0 = p1NFold := funext fun y => L.ex_zero (p1NFold y)

/-- Matching values of `η` at the node give matching values of `exp_{u₀}(η)`. -/
lemma p1NPre_matching {η : Section E2 twoSpheres} (hm : IsMatchingSection twoSpheres η) :
    p1NPre L η (Sum.inl (pt 2)) = p1NPre L η (Sum.inr (pt 2)) := by
  have h : (η (Sum.inl (pt 2)) : E2) = η (Sum.inr (pt 2)) := hm _ _ rfl
  simp only [p1NPre, p1NFold_inl, p1NFold_inr, h]

/-- **The map over `a = 0`**: `M_c ∘ exp_{u₀}(η)`. -/
def p1NMap0 (c : p1Conf3) (η : Section E2 twoSpheres) : twoSpheres.S → S2 :=
  p1Mob c ∘ p1NPre L η

/-- At `η = 0` it is the centre `u_c`. -/
@[simp] lemma p1NMap0_zero (c : p1Conf3) : p1NMap0 L c 0 = p1NCentreU c := by
  rw [p1NMap0, p1NPre_zero]; rfl

lemma p1NMap0_matching (c : p1Conf3) {η : Section E2 twoSpheres}
    (hm : IsMatchingSection twoSpheres η) :
    p1NMap0 L c η (Sum.inl (pt 2)) = p1NMap0 L c η (Sum.inr (pt 2)) :=
  congrArg (p1Mob c) (p1NPre_matching L hm)

/-- The value at a point of the main sphere where `η` vanishes. -/
lemma p1NMap0_of_zero (c : p1Conf3) {η : Section E2 twoSpheres} {y : S2}
    (h : η (Sum.inl y) = 0) : p1NMap0 L c η (Sum.inl y) = p1Mob c y := by
  change p1Mob c (L.ex ⟨p1NFold (Sum.inl y), η (Sum.inl y)⟩) = _
  rw [h]
  exact congrArg (p1Mob c) (L.ex_zero y)

/-- **The glued map `⊕_a W`** on the sphere model of `S_a`: `W` on the main sphere where the
cut-off is `1`, and `φ⁻¹(β φ(W(z)) + (1 - β) φ(W(z')))` in the neck, `φ` the chart of `S²` at
`e₂`. -/
def p1NGl (β : ℝ → ℝ) (a : ℂ) (W : twoSpheres.S → S2) (y : S2) : S2 :=
  if y = -pt 2 ∨ nodeSec_b β (glLength a) (nodeU_chart y) = 1 then W (Sum.inl y)
  else (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm
    (nodeSec_G β a (fun x => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (W x)) y)

lemma p1NGl_of_one {β : ℝ → ℝ} {a : ℂ} (W : twoSpheres.S → S2) {y : S2}
    (h : nodeSec_b β (glLength a) (nodeU_chart y) = 1) : p1NGl β a W y = W (Sum.inl y) :=
  if_pos (Or.inr h)

/-- **The map over `a ≠ 0`**, on the sphere model of `S_a`:
`M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹`. -/
def p1NMapSa (c : p1Conf3) (β : ℝ → ℝ) (a : ℂ) (η : Section E2 twoSpheres) : S2 → S2 :=
  p1Mob c ∘ p1NGl β a (p1NPre L η) ∘ nodeSa_mobInv (nodeSa_c a)

/-! ## 2. The objects over `a = 0` -/

/-- **The regularity of a map from the nodal domain**: continuous, of class `(3, d)` at the
nodal points, `H³_loc` elsewhere, matching at the node. -/
structure P1NReg0 (d : ℝ) (u : twoSpheres.S → S2) : Prop where
  continuous : Continuous u
  nodal : ∀ x ∈ twoSpheres.nodalPts, twoSpheres.IsClassNear (E := E2) 3 d u x
  regular : ∀ x ∉ twoSpheres.nodalPts, twoSpheres.IsHlocNear (E := E2) 3 u x
  matching : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2))

/-- **The area facts over `a = 0`**: positive on the main sphere, `≥ 0` on the ghost. -/
structure P1NArea0 (u : twoSpheres.S → S2) : Prop where
  main : ∀ y : S2, 0 < twoSpheres.area omS2 u (Sum.inl y)
  ghost : ∀ y : S2, 0 ≤ twoSpheres.area omS2 u (Sum.inr y)

/-- The stabilized object `(twoSpheres, u)`, with four marked points. -/
def p1NObj4 (d : ℝ) (u : twoSpheres.S → S2) (hr : P1NReg0 d u) (har : P1NArea0 u) :
    StableMap omS2 4 3 d where
  dom := twoSpheres
  u := u
  continuous := hr.continuous
  nodal p hp x hx := hr.nodal x ⟨p, hp, hx⟩
  regular x h := hr.regular x fun ⟨p, hp, hx⟩ => h p hp hx
  matching x y h := by
    have h' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := h
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hr.matching
    · exact hr.matching.symm
  area_nonneg x := by
    rcases x with y | y
    · exact (har.main y).le
    · exact har.ghost y
  stable x h := absurd h (twoSpheres_not_unstable x)

/-- **The object over `a = 0`** of the stratum `s`: `(p1NDom0 s, u)`, a stable map of class
`(3, d)` with three marked points. -/
def p1NObj0 (s : Fin 3) (d : ℝ) (u : twoSpheres.S → S2) (hr : P1NReg0 d u) (har : P1NArea0 u) :
    StableMap omS2 3 3 d :=
  (p1NObj4 d u hr har).forgetMarked (p1NLab s) fun x h => by
    rcases x with y | y
    · exact har.main y
    · exact absurd h (p1NDom0_not_unstable_inr s y)

@[simp] lemma p1NObj0_u (s : Fin 3) (d : ℝ) (u : twoSpheres.S → S2) (hr : P1NReg0 d u)
    (har : P1NArea0 u) : (p1NObj0 s d u hr har).u = u := rfl

lemma p1NObj0_dom (s : Fin 3) (d : ℝ) (u : twoSpheres.S → S2) (hr : P1NReg0 d u)
    (har : P1NArea0 u) : (p1NObj0 s d u hr har).dom = p1NDom0 s := rfl

/-- The centre satisfies the regularity. -/
theorem p1NReg0_centre (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi) :
    P1NReg0 d (p1NCentreU c) where
  continuous := (p1NCentre4 c d hd).continuous
  nodal x hx := by
    obtain ⟨p, hp, hxp⟩ := hx
    exact (p1NCentre4 c d hd).nodal p hp x hxp
  regular x hx := (p1NCentre4 c d hd).regular x fun p hp hxp => hx ⟨p, hp, hxp⟩
  matching := (p1NCentre4 c d hd).matching _ _ rfl

/-- The centre satisfies the area facts. -/
theorem p1NArea0_centre (c : p1Conf3) : P1NArea0 (p1NCentreU c) where
  main := p1NCentre_area_pos c
  ghost := p1NCentre_area_ghost c

/-- At the centre the object is `p1NCentre`. -/
theorem p1NObj0_centre (s : Fin 3) (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi) :
    (p1NObj0 s d (p1NCentreU c) (p1NReg0_centre c hd) (p1NArea0_centre c)).dom =
        (p1NCentre s c d hd).dom ∧
      (p1NObj0 s d (p1NCentreU c) (p1NReg0_centre c hd) (p1NArea0_centre c)).u =
        (p1NCentre s c d hd).u :=
  ⟨rfl, rfl⟩

/-! ## 3. The objects over `a ≠ 0` -/

/-- **The regularity of a map from the sphere model of `S_a`**: continuous and `H³_loc`. -/
structure P1NRegSa (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (u : S2 → S2) : Prop where
  continuous : Continuous u
  regular : ∀ x, (nodeSa_surf a ha0 ha).IsHlocNear (E := E2) 3 u x

/-- **The area fact over `a ≠ 0`**: the area of the map on `S_a` is `≥ 0`. -/
def P1NAreaSa (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (u : S2 → S2) : Prop :=
  ∀ x, 0 ≤ (nodeSa_surf a ha0 ha).area omS2 u x

/-- **The object over `a ≠ 0`** of the stratum `s`: `(p1NDomSa s a, u)`, a stable map of class
`(3, d)` with three marked points; the domain is a sphere with three marked points. -/
def p1NObjSa (s : Fin 3) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (d : ℝ) (u : S2 → S2)
    (hr : P1NRegSa a ha0 ha u) (har : P1NAreaSa a ha0 ha u) : StableMap omS2 3 3 d :=
  StableMap.forgetMarked (om := omS2) (k := 3) (δ := d)
    { dom := nodeSa_surf a ha0 ha
      u := u
      continuous := hr.continuous
      nodal := fun p hp => absurd hp (Set.notMem_empty p)
      regular := fun x _ => hr.regular x
      matching := fun _ _ h => absurd h (Set.notMem_empty _)
      area_nonneg := har
      stable := fun x h => absurd h (nodeSa_not_unstable (a := a) (ha0 := ha0) (ha := ha) x) }
    (p1NLab s) fun x h => absurd h (p1NDomSa_not_unstable s a ha0 ha x)

@[simp] lemma p1NObjSa_u (s : Fin 3) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (d : ℝ)
    (u : S2 → S2) (hr : P1NRegSa a ha0 ha u) (har : P1NAreaSa a ha0 ha u) :
    (p1NObjSa s a ha0 ha d u hr har).u = u := rfl

lemma p1NObjSa_dom (s : Fin 3) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (d : ℝ)
    (u : S2 → S2) (hr : P1NRegSa a ha0 ha u) (har : P1NAreaSa a ha0 ha u) :
    (p1NObjSa s a ha0 ha d u hr har).dom = p1NDomSa s a ha0 ha := rfl

/-! ## 4. The sections of the points of `E_{u₀}` -/

section Eta

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

lemma p1NEuSc_mem (x : (p1NEuSc hA δ h0 hmono hD) 0) : x.1 ∈ p1NEu hA δ h0 hmono := x.2

/-- **The section `η_x` along `u₀` represented by a point `x` of `E_{u₀}`.** -/
def p1NEta (x : (p1NEuSc hA δ h0 hmono hD) 0) : Section E2 twoSpheres :=
  ((mem_p1NEu_iff hA δ h0 hmono).1 (p1NEuSc_mem hA δ h0 hmono hD x)).choose

/-- `η_x` is continuous, has matching values at the node, is represented by `x`, and vanishes
at the stabilization point. -/
theorem p1NEta_spec (x : (p1NEuSc hA δ h0 hmono hD) 0) :
    IsContSection p1NFold (p1NEta hA δ h0 hmono hD x) ∧
      IsMatchingSection twoSpheres (p1NEta hA δ h0 hmono hD x) ∧
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
        (p1NEta hA δ h0 hmono hD x) x.1 ∧
      p1NEta hA δ h0 hmono hD x (Sum.inl (pt 1)) = 0 :=
  ((mem_p1NEu_iff hA δ h0 hmono).1 (p1NEuSc_mem hA δ h0 hmono hD x)).choose_spec

/-- `η_x` is the only continuous section represented by `x`. -/
theorem p1NEta_eq {x : (p1NEuSc hA δ h0 hmono hD) 0} {η : Section E2 twoSpheres}
    (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η x.1) :
    p1NEta hA δ h0 hmono hD x = η :=
  p1n_rep_unique δ h0 hmono contMDiff_p1NFold.continuous (p1NAtlas A hA)
    (p1NEta_spec hA δ h0 hmono hD x).1 (p1NEta_spec hA δ h0 hmono hD x).2.2.1 hc hr

/-- `η_0 = 0`. -/
theorem p1NEta_zero : p1NEta hA δ h0 hmono hD 0 = 0 := by
  let ι : (p1NEuSc hA δ h0 hmono hD) 0 →L[ℝ] (blocks (p1NAtlas A hA) δ h0 hmono) 0 :=
    ((blocks A δ h0 hmono).levelSub (p1NEu hA δ h0 hmono) 0).subtypeL
  have hz : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (0 : Section E2 twoSpheres) (ι 0) := by
    rw [map_zero]; exact isRep_zero
  exact p1NEta_eq hA δ h0 hmono hD (x := 0) (isContSection_zero (X := twoSpheres) (u := p1NFold)) hz

/-- **The map of the chart over `a = 0`** at the point `x` of `E_{u₀}`: it takes the value
`M_c(e₁) = c₁` at the stabilization point, matching values at the node, and at `x = 0` it is
the centre `u_c`. -/
theorem p1NMap0_eta (c : p1Conf3) (x : (p1NEuSc hA δ h0 hmono hD) 0) :
    p1NMap0 L c (p1NEta hA δ h0 hmono hD x) (Sum.inl (pt 1)) = p1Pt c 1 ∧
      p1NMap0 L c (p1NEta hA δ h0 hmono hD x) (Sum.inl (pt 2)) =
        p1NMap0 L c (p1NEta hA δ h0 hmono hD x) (Sum.inr (pt 2)) ∧
      p1NMap0 L c (p1NEta hA δ h0 hmono hD 0) = p1NCentreU c := by
  have hs := p1NEta_spec hA δ h0 hmono hD x
  refine ⟨?_, p1NMap0_matching L c hs.2.1, ?_⟩
  · rw [p1NMap0_of_zero L c hs.2.2.2, p1Mob_eval]
  · rw [p1NEta_zero, p1NMap0_zero]

end Eta

end GWMemoir
