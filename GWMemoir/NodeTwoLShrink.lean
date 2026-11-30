import GWMemoir.NodeTwoMfd

/-!
# The shrunken disk structure of the chain of three spheres, and the map `φ_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (pp. 13–14) and §3.2,
Lemma 3.14 (pp. 70–71), for the chain of three spheres with two nodal pairs of
`GWMemoir.NodeTwoSurf`.

The second good family differs in the small disk structure at both nodal pairs.  At each node
the disks are shrunk as in `GWMemoir.SaDiskLowDDisks`, by `h_{x,1}, h_{y,1} ≥ 0` at the first
node and by `h_{x,2}, h_{y,2} ≥ 0` at the second (`nodeU_Disks.shrinkXY`), with
`h_i = (h_{x,i} + h_{y,i})/2` and `b_i = α_{h_i}(a_i)`.

* `nodeTwo_G Ψ D R`: the second gluing with any model `Ψ : X → S²` of the first sphere,
  `((X \ Ψ⁻¹ D_x) ∪ (C \ D_y)) ∪ Z_R`; for a bijection `Ψ` it is `nodeU_Sa D R`
  (`nodeTwo_Gequiv`).
* `nodeTwo_Psi'' b₁ = M_{1/c''} ∘ Φ''_{b₁}`, `c'' = c(b₁) e^{-2π h_{y,1}}`: the glued surface
  `S''_{b₁}` of the shrunken disks at the first node, read in the coordinate `σ_B`.
  **`nodeTwo_Psi''_φ`**: `Ψ''_{b₁} ∘ φ_{a₁} = Ψ_{a₁}`, with `φ_{a₁}` the map `sdlD_φ` of the first
  node.  So the coordinate `σ_B` is the same on both sides.
* **`nodeTwo_Sa''`**: `S''_{(b₁, b₂)} = ((S''_{b₁} \ D''_{x₂}) ∪ (C \ D''_{y₂})) ∪ Z_{b₂}`, with
  `D''_{x₂}`, `D''_{y₂}` the disks of the shrunken structure at the second node, and its
  identification `nodeTwo_e''` with `S²`.
* **`nodeTwo_φ`**: `φ_{(a₁, a₂)} : S_{(a₁, a₂)} → S''_{(b₁, b₂)}`, node by node: the map
  `sdlD_φ` of the first node on `S_{a₁} \ D_{x₂}` (the identity on the cores, the shift on
  `Z_{a₁}`), the identity on `C \ D_{y₂}`, and the map `sdlD_φ` of the second node on
  `Z_{a₂}` (`[s, t] ↦ [s - h_{x,2}, t]` in the middle, `nodeTwo_φ_cyl2`).
* **`nodeTwo_e''_φ`**: `Φ''_{(b₁, b₂)} ∘ φ_{(a₁, a₂)} = M_λ ∘ Φ_{(a₁, a₂)}`, `M_λ : z ↦ λ z`,
  `λ = e^{2π h_{x,2}}`; hence **`nodeTwo_φ_bijective`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Scalings of `S²` -/

lemma nodeTwo_scale_scale {l m : ℂ} (hl : l ≠ 0) (hm : m ≠ 0) (y : S2) :
    sdlJ_scale l hl (sdlJ_scale m hm y) = sdlJ_scale (l * m) (mul_ne_zero hl hm) y := by
  by_cases hy : y = -pt 2
  · subst hy
    rw [nodeTwo_scale_neg, nodeTwo_scale_neg, nodeTwo_scale_neg]
  · rw [← nodeSa_chi_symm_chi hy, sdlJ_scale_chi, sdlJ_scale_chi, sdlJ_scale_chi, mul_assoc]

lemma nodeTwo_scale_congr {l m : ℂ} (hl : l ≠ 0) (hm : m ≠ 0) (h : l = m) (y : S2) :
    sdlJ_scale l hl y = sdlJ_scale m hm y := by
  subst h
  rfl

/-! ## 2. The second gluing, with any model of the first sphere -/

section Glue

variable {X : Type} (Ψ : X → S2) (D : nodeU_Disks) (R : ℝ)

/-- **The gluing at the second node**, with the first sphere read through `Ψ : X → S²`:
`((X \ Ψ⁻¹ D_x) ∪ (C \ D_y)) ∪ Z_R`. -/
def nodeTwo_G : Type :=
  ({x : X // (Sum.inl (Ψ x) : twoSpheres.S) ∉ D.Dx} ⊕
    {p : S2 // (Sum.inr p : twoSpheres.S) ∉ D.Dy}) ⊕ Zcyl R

variable {Ψ D R} (hl : ∀ p : S2, (Sum.inl p : twoSpheres.S) ∉ D.Dy)
  (hr : ∀ p : S2, (Sum.inr p : twoSpheres.S) ∉ D.Dx)

/-- `nodeTwo_G Ψ D R → nodeU_Sa D R`, by `Ψ` on `X`. -/
def nodeTwo_Gmap : nodeTwo_G Ψ D R → nodeU_Sa D R :=
  Sum.elim (Sum.elim (fun x => Sum.inl ⟨Sum.inl (Ψ x.1), x.2, hl _⟩)
    (fun p => Sum.inl ⟨Sum.inr p.1, hr _, p.2⟩)) Sum.inr

theorem nodeTwo_Gmap_bijective (hΨ : Bijective Ψ) :
    Bijective (nodeTwo_Gmap (Ψ := Ψ) (R := R) hl hr) := by
  constructor
  · rintro ((⟨x, hx⟩ | ⟨p, hp⟩) | y) ((⟨x', hx'⟩ | ⟨p', hp'⟩) | y') h
    · have h1 := Sum.inl_injective (congrArg Subtype.val (Sum.inl_injective h))
      cases hΨ.1 h1
      rfl
    · exact absurd (congrArg Subtype.val (Sum.inl_injective h)) Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr
    · exact absurd (congrArg Subtype.val (Sum.inl_injective h)) Sum.inr_ne_inl
    · cases Sum.inr_injective (congrArg Subtype.val (Sum.inl_injective h))
      rfl
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact absurd h Sum.inr_ne_inl
    · cases Sum.inr_injective h
      rfl
  · rintro (⟨p | p, h1, h2⟩ | y)
    · obtain ⟨x, rfl⟩ := hΨ.2 p
      exact ⟨Sum.inl (Sum.inl ⟨x, h1⟩), rfl⟩
    · exact ⟨Sum.inl (Sum.inr ⟨p, h2⟩), rfl⟩
    · exact ⟨Sum.inr y, rfl⟩

/-- **The second gluing is the one-node construction** `nodeU_Sa D R`. -/
def nodeTwo_Gequiv (hΨ : Bijective Ψ) : nodeTwo_G Ψ D R ≃ nodeU_Sa D R :=
  Equiv.ofBijective _ (nodeTwo_Gmap_bijective (R := R) hl hr hΨ)

end Glue

/-! ## 3. The shrunken disks of the standard structure -/

section Std

variable {hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy)

lemma nodeTwo_inl_not_Dy (p : S2) :
    (Sum.inl p : twoSpheres.S) ∉ (nodeU_stdDisks.shrinkXY hx0 hy0).Dy := fun h =>
  nodeSa_inl_not_mem_Dy p (sdlD_Dy_sub _ hx0 hy0 h)

lemma nodeTwo_inr_not_Dx (p : S2) :
    (Sum.inr p : twoSpheres.S) ∉ (nodeU_stdDisks.shrinkXY hx0 hy0).Dx := fun h =>
  nodeSa_inr_not_mem_Dx p (sdlD_Dx_sub _ hx0 hy0 h)

lemma nodeTwo_cy_ne (b : ℂ) (hy : ℝ) : sdlJ_cy b hy ≠ 0 :=
  mul_ne_zero (nodeSa_c_ne_zero b) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

variable (b : ℂ)

/-- **`Ψ''_b = M_{1/c''} ∘ Φ''_b : S''_b → S²`**, `c'' = c(b) e^{-2π h_y}`: the glued surface of
`D'' = D.shrinkXY h_x h_y` at `b`, read in the coordinate `σ_B` of its second sphere. -/
def nodeTwo_Psi'' (x : nodeU_Sa (nodeU_stdDisks.shrinkXY hx0 hy0) (glLength b)) : S2 :=
  sdlJ_scale (sdlJ_cy b hy)⁻¹ (inv_ne_zero (nodeTwo_cy_ne b hy)) (sdlJ_Phi b hx0 hy0 x)

variable {a b : ℂ} (hlen : glLength a = glLength b + hx + hy) (htw : glTwist b = glTwist a)

include hlen htw in
/-- **`Ψ''_b ∘ φ_a = Ψ_a`**: the map `φ_a` of the first node preserves the coordinate `σ_B`. -/
theorem nodeTwo_Psi''_φ (x : nodeU_Sa nodeU_stdDisks (glLength a)) :
    nodeTwo_Psi'' hx0 hy0 b (sdlD_φ hx0 hy0 nodeU_stdDisks hlen (glTwist a) x) =
      nodeTwo_Psi a x := by
  unfold nodeTwo_Psi'' nodeTwo_Psi
  rw [sdlJ_Phi_φ hx0 hy0 hlen htw, nodeTwo_scale_scale]
  refine nodeTwo_scale_congr _ _ ?_ _
  rw [sdlJ_cy_eq hlen htw]
  field_simp [sdlJ_l_ne hx, nodeSa_c_ne_zero a]

include hlen htw in
theorem nodeTwo_Psi''_bijective (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hR' : 0 ≤ glLength b) :
    Bijective (nodeTwo_Psi'' hx0 hy0 b) :=
  (sdlJ_scale _ (inv_ne_zero (nodeTwo_cy_ne b hy))).toEquiv.bijective.comp
    (sdlJ_Phi_bijective hx0 hy0 hlen htw ha0 ha hR')

end Std

/-! ## 4. The glued surface `S''_{(b₁, b₂)}` of the shrunken disks -/

section Surf

variable {hx₁ hy₁ hx₂ hy₂ : ℝ} (hx₁0 : 0 ≤ hx₁) (hy₁0 : 0 ≤ hy₁) (hx₂0 : 0 ≤ hx₂)
  (hy₂0 : 0 ≤ hy₂) (b₁ b₂ : ℂ)

/-- **The glued surface of the shrunken disks**,
`S''_{(b₁, b₂)} = ((S''_{b₁} \ D''_{x₂}) ∪ (C \ D''_{y₂})) ∪ Z_{b₂}`: the first node glued with
`D.shrinkXY h_{x,1} h_{y,1}` at `b₁`, the second with `D.shrinkXY h_{x,2} h_{y,2}` at `b₂`. -/
def nodeTwo_Sa'' : Type :=
  nodeTwo_G (nodeTwo_Psi'' hx₁0 hy₁0 b₁) (nodeU_stdDisks.shrinkXY hx₂0 hy₂0) (glLength b₂)

variable {a₁ a₂ b₁ b₂} (hlen₁ : glLength a₁ = glLength b₁ + hx₁ + hy₁)
  (htw₁ : glTwist b₁ = glTwist a₁) (hlen₂ : glLength a₂ = glLength b₂ + hx₂ + hy₂)
  (htw₂ : glTwist b₂ = glTwist a₂) (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
  (ha₂ : ‖a₂‖ < 1 / 2) (hR₁ : 0 ≤ glLength b₁) (hR₂ : 0 ≤ glLength b₂)

/-- `S''_{(b₁, b₂)}` is the one-node glued surface of the shrunken disks at the second node. -/
def nodeTwo_G'' : nodeTwo_Sa'' hx₁0 hy₁0 hx₂0 hy₂0 b₁ b₂ ≃
    nodeU_Sa (nodeU_stdDisks.shrinkXY hx₂0 hy₂0) (glLength b₂) :=
  nodeTwo_Gequiv (nodeTwo_inl_not_Dy hx₂0 hy₂0) (nodeTwo_inr_not_Dx hx₂0 hy₂0)
    (nodeTwo_Psi''_bijective hx₁0 hy₁0 hlen₁ htw₁ ha0₁ ha₁ hR₁)

/-- **The identification `Φ''_{(b₁, b₂)} : S''_{(b₁, b₂)} ≃ S²`.** -/
def nodeTwo_e'' : nodeTwo_Sa'' hx₁0 hy₁0 hx₂0 hy₂0 b₁ b₂ ≃ S2 :=
  (nodeTwo_G'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ ha0₁ ha₁ hR₁).trans
    (Equiv.ofBijective _ (sdlJ_Phi_bijective hx₂0 hy₂0 hlen₂ htw₂ ha0₂ ha₂ hR₂))

/-! ## 5. The map `φ_{(a₁, a₂)}` -/

include htw₁ ha0₁ ha₁ in
lemma nodeTwo_φ_mem1 (x : {x : nodeU_Sa nodeU_stdDisks (glLength a₁) // ¬ nodeTwo_Dx2 a₁ x}) :
    (Sum.inl (nodeTwo_Psi'' hx₁0 hy₁0 b₁
      (sdlD_φ hx₁0 hy₁0 nodeU_stdDisks hlen₁ (glTwist a₁) x.1)) : twoSpheres.S) ∉
      (nodeU_stdDisks.shrinkXY hx₂0 hy₂0).Dx := by
  rw [nodeTwo_Psi''_φ hx₁0 hy₁0 hlen₁ htw₁]
  exact fun h => x.2 ((nodeTwo_Dx2_iff ha0₁ ha₁ x.1).2
    ((nodeSa_mem_Dx _).1 (sdlD_Dx_sub _ hx₂0 hy₂0 h)))

lemma nodeTwo_φ_mem3 (p : {p : S2 // ¬ nodeSa_disc p}) :
    (Sum.inr p.1 : twoSpheres.S) ∉ (nodeU_stdDisks.shrinkXY hx₂0 hy₂0).Dy := fun h =>
  p.2 ((nodeSa_mem_Dy _).1 (sdlD_Dy_sub _ hx₂0 hy₂0 h))

/-- **`φ_{(a₁, a₂)} : S_{(a₁, a₂)} → S''_{(b₁, b₂)}`**, node by node: `sdlD_φ` of the first node
on `S_{a₁} \ D_{x₂}`, the identity on `C \ D_{y₂}`, and `sdlD_φ` of the second node on
`Z_{a₂}`. -/
def nodeTwo_φ : nodeTwo_Sa a₁ a₂ → nodeTwo_Sa'' hx₁0 hy₁0 hx₂0 hy₂0 b₁ b₂ :=
  Sum.elim (Sum.elim
    (fun x => Sum.inl (Sum.inl ⟨sdlD_φ hx₁0 hy₁0 nodeU_stdDisks hlen₁ (glTwist a₁) x.1,
      nodeTwo_φ_mem1 hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ ha0₁ ha₁ x⟩))
    (fun p => Sum.inl (Sum.inr ⟨p.1, nodeTwo_φ_mem3 hx₂0 hy₂0 p⟩)))
    (fun y => (nodeTwo_G'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ ha0₁ ha₁ hR₁).symm
      (sdlD_φ hx₂0 hy₂0 nodeU_stdDisks hlen₂ (glTwist a₂) (Sum.inr y)))

/-- **`φ` is `sdlD_φ` of the second node, read through the two second gluings.** -/
theorem nodeTwo_G''_φ (x : nodeTwo_Sa a₁ a₂) :
    nodeTwo_G'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ ha0₁ ha₁ hR₁
        (nodeTwo_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ ha0₁ ha₁ hR₁ x) =
      sdlD_φ hx₂0 hy₂0 nodeU_stdDisks hlen₂ (glTwist a₂) (nodeTwo_equivOne ha0₁ ha₁ x) := by
  rcases x with (x | p) | y
  · exact congrArg Sum.inl (Subtype.ext (congrArg Sum.inl
      (nodeTwo_Psi''_φ hx₁0 hy₁0 hlen₁ htw₁ x.1)))
  · rfl
  · exact (nodeTwo_G'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ ha0₁ ha₁ hR₁).apply_symm_apply _

/-- **`Φ''_{(b₁, b₂)} ∘ φ_{(a₁, a₂)} = M_λ ∘ Φ_{(a₁, a₂)}`**, `λ = e^{2π h_{x,2}}`. -/
theorem nodeTwo_e''_φ (x : nodeTwo_Sa a₁ a₂) :
    nodeTwo_e'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂
        (nodeTwo_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ ha0₁ ha₁ hR₁ x) =
      sdlJ_scale (sdlJ_l hx₂) (sdlJ_l_ne hx₂) (nodeTwo_e ha0₁ ha₁ ha0₂ ha₂ x) := by
  change sdlJ_Phi b₂ hx₂0 hy₂0 (nodeTwo_G'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ ha0₁ ha₁ hR₁
      (nodeTwo_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ ha0₁ ha₁ hR₁ x)) =
    sdlJ_scale (sdlJ_l hx₂) (sdlJ_l_ne hx₂) (nodeSa_Phi a₂ (nodeTwo_equivOne ha0₁ ha₁ x))
  rw [nodeTwo_G''_φ, sdlJ_Phi_φ hx₂0 hy₂0 hlen₂ htw₂]

include htw₂ ha0₂ ha₂ hR₂ in
/-- **`φ_{(a₁, a₂)}` is a bijection.** -/
theorem nodeTwo_φ_bijective :
    Bijective (nodeTwo_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ ha0₁ ha₁ hR₁) := by
  have e : nodeTwo_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ ha0₁ ha₁ hR₁ =
      (nodeTwo_e'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂).symm ∘
        sdlJ_scale (sdlJ_l hx₂) (sdlJ_l_ne hx₂) ∘ nodeTwo_e ha0₁ ha₁ ha0₂ ha₂ := by
    funext x
    exact ((nodeTwo_e'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁
      hR₂).symm_apply_eq.2 (nodeTwo_e''_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁
        ha0₂ ha₂ hR₁ hR₂ x).symm).symm
  rw [e]
  exact (nodeTwo_e'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁
    hR₂).symm.bijective.comp ((sdlJ_scale _ _).toEquiv.bijective.comp
      (nodeTwo_e ha0₁ ha₁ ha0₂ ha₂).bijective)

/-- **`φ` on the pieces**: the identity on the cores `A \ D_{x₁}`, `B \ (D_{y₁} ∪ D_{x₂})` and
`C \ D_{y₂}`, the map `sdlD_φ` of the first node on `Z_{a₁}`, and in the middle of `Z_{a₂}` the
shift `[s, t] ↦ [s - h_{x,2}, t] ∈ Z_{b₂}`. -/
theorem nodeTwo_φ_pieces :
    (∀ p hp, ∃ h, nodeTwo_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ ha0₁ ha₁ hR₁
        (nodeTwo_ptA a₁ a₂ p hp) = Sum.inl (Sum.inl
          ⟨Sum.inl ⟨Sum.inl p, sdlD_core_mono _ hx₁0 hy₁0 (nodeSa_core1 p hp).2⟩, h⟩)) ∧
    (∀ z, ∃ h, nodeTwo_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ ha0₁ ha₁ hR₁
        (nodeTwo_ptZ1 a₁ a₂ z) = Sum.inl (Sum.inl
          ⟨sdlD_φ hx₁0 hy₁0 nodeU_stdDisks hlen₁ (glTwist a₁) (Sum.inr z), h⟩)) ∧
    (∀ p hp hs, ∃ h, nodeTwo_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ ha0₁ ha₁ hR₁
        (nodeTwo_ptB a₁ a₂ p hp hs) = Sum.inl (Sum.inl
          ⟨Sum.inl ⟨Sum.inr p, sdlD_core_mono _ hx₁0 hy₁0 (nodeSa_core2 p hp).2⟩, h⟩)) ∧
    (∀ p hp, nodeTwo_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ ha0₁ ha₁ hR₁
        (nodeTwo_ptC a₁ a₂ p hp) =
      Sum.inl (Sum.inr ⟨p, nodeTwo_φ_mem3 hx₂0 hy₂0 ⟨p, hp⟩⟩)) ∧
    ∀ (y : Zcyl (glLength a₂)) (h1 : hx₂ ≤ y.1.1) (h2 : y.1.1 ≤ glLength b₂ + hx₂),
      nodeTwo_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ ha0₁ ha₁ hR₁ (nodeTwo_ptZ2 a₁ a₂ y) =
        Sum.inr (⟨y.1.1 - hx₂, by linarith, by linarith⟩, y.2) := by
  refine ⟨fun p hp => ⟨_, rfl⟩, fun z => ⟨_, rfl⟩, fun p hp hs => ⟨_, rfl⟩, fun p hp => rfl,
    fun y h1 h2 => ?_⟩
  apply (nodeTwo_G'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ ha0₁ ha₁ hR₁).injective
  rw [nodeTwo_G''_φ]
  change sdlD_φ hx₂0 hy₂0 nodeU_stdDisks hlen₂ (glTwist a₂) (Sum.inr y) = _
  simp only [sdlD_φ]
  rw [dif_neg (not_lt.2 h1), dif_neg (not_lt.2 h2)]
  rfl

end Surf

end GWMemoir
