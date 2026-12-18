import GWMemoir.P1CornerObjFar

/-!
# The objects of the corner charts, for the four domain types

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1–1.4
(pp. 3–4), Definition 3.1 (p. 63) and Definition 3.9 (p. 70: the uniformizer
`(a, η) ↦ (S_a, ⊕_a exp_u(η))`), for the corner charts of `M̄₀,₃(ℙ¹, 1)` on the chain `chain3`
(`GWMemoir.P1CornerDom`, `GWMemoir.P1CornerGlue`, `GWMemoir.P1CornerRegAdm`).  The stable maps
with the five marked points `(σ₁, σ₂, z_k, z_i, z_j)`:

* type `00`: **`p1CObj00 d u hr har`** on `p1CDom00 = chain3.X`, from the regularity `NTOCReg d u`
  and the area facts `P1coArea00 u` (area `> 0` on `A`, `≥ 0` on `B`, `C`);
* type `10`: **`p1CObj10 h hβ κ`** on `p1CDom10 a₁`, the map `p1CMap10`, for an admissible
  section `η` (`P1CornerAdm`), built with `p1NObjM`;
* type `01`: **`p1CObj01 h hβ κ`** on `p1CDom01 a₂`, the map `p1CMap01`;
* type `11`: **`p1CObj11 h hβ κ`** on `p1CDom11 a₁ a₂`, the map `p1CMap11`, built with
  `p1NObjSphM` on the points `p1cdW c₁ c₂`.

The domains are `p1CDom00`, `p1CDom10`, `p1CDom01`, `p1CDom11` (`p1CObj00_dom`, …, all `rfl`).

## Forgetting `σ₁, σ₂`

For the labels `p1cdLab τ` (the points `z_i, z_j, z_k`): on the chain only `A` becomes unstable
(`p1co00F_ghost`: `B` carries `z_k` and two nodal points, `C` carries `z_i, z_j` and a nodal
point); over type `10` only the first sphere (`p1co10F_ghost`: the second carries `z_i, z_j` and
the node); over type `01` only the first sphere (`p1co01F_ghost`: the second carries
`z_k, z_i, z_j`); type `11` stays stable (`p1co11F_stable`).  The first sphere carries the main
component and positive area, so the forgetful objects `p1CObj00F`, `p1CObj10F`, `p1CObj01F`,
`p1CObj11F` are stable maps with three marked points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Type `00`: the chain -/

/-- **The area facts on the chain**: `> 0` on the main sphere `A`, `≥ 0` on the ghosts `B`,
`C`. -/
structure P1coArea00 (u : chain3.X.S → S2) : Prop where
  main : ∀ z : S2, 0 < chain3.X.area omS2 u (NTSph.comp chain3.k 0 z)
  ghost1 : ∀ z : S2, 0 ≤ chain3.X.area omS2 u (NTSph.comp chain3.k 1 z)
  ghost2 : ∀ z : S2, 0 ≤ chain3.X.area omS2 u (NTSph.comp chain3.k 2 z)

theorem P1coArea00.nonneg {u : chain3.X.S → S2} (h : P1coArea00 u) (x : chain3.X.S) :
    0 ≤ chain3.X.area omS2 u x := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := 2) x
  fin_cases v
  · exact (h.main z).le
  · exact h.ghost1 z
  · exact h.ghost2 z

/-- **The object of type `00`**: `(chain3.X, u)` with the five marked points, a stable map of
class `(3, d)`. -/
def p1CObj00 (d : ℝ) (u : chain3.X.S → S2) (hr : NTOCReg (T := chain3) d u)
    (har : P1coArea00 u) : StableMap omS2 5 3 d where
  dom := p1CDom00
  u := u
  continuous := hr.continuous
  nodal p hp x hx := hr.nodal x ⟨p, hp, hx⟩
  regular x h := hr.regular x fun ⟨p, hp, hx⟩ => h p hp hx
  matching := hr.matching
  area_nonneg := har.nonneg
  stable x h := absurd h (p1cd00_not_unstable x)

section Zero

variable (d : ℝ) (u : chain3.X.S → S2) (hr : NTOCReg (T := chain3) d u) (har : P1coArea00 u)

lemma p1CObj00_dom : (p1CObj00 d u hr har).dom = p1CDom00 := rfl

@[simp] lemma p1CObj00_u : (p1CObj00 d u hr har).u = u := rfl

/-- Objects of type `00` with equal maps are equal. -/
theorem p1CObj00_congr {u' : chain3.X.S → S2} (hu : u = u') (hr' : NTOCReg (T := chain3) d u')
    (har' : P1coArea00 u') : p1CObj00 d u hr har = p1CObj00 d u' hr' har' := by
  subst hu; rfl

end Zero

/-- **The objects of type `00` at the points of `E_c` of small norm**: for a chart on the chain
and a Möbius map `M_κ` there is `r > 0` such that for `‖x‖ < r` the map `p1CMapE00 C κ x`
satisfies `NTOCReg δ₀` and `P1coArea00`. -/
theorem p1co_exists_obj00 (C : NTChart chain3 ntCentre3) (κ : p1Conf3) :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r →
      NTOCReg (T := chain3) (C.δ 0) (p1CMapE00 C κ x) ∧ P1coArea00 (p1CMapE00 C κ x) := by
  obtain ⟨r, hr, h⟩ := ntoc_exists_obj C C.L ntocStd_ntCentre3 κ C.hδ0 (C.hδ 0)
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨hc, hm, hrep, -⟩ := ntocEta_spec C x
  obtain ⟨h1, h2, h3⟩ := h _ x.1 hc hm hrep hx
  exact ⟨h1, fun z => h3 0 p1co_zero_mem_main ntoc_chain3_nodal z,
    fun z => (h2 1 (by rw [ntCentre3_main]; decide) z).ge,
    fun z => (h2 2 (by rw [ntCentre3_main]; decide) z).ge⟩

/-! ## 2. Types `10`, `01`, `11` -/

section Glued

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (h : P1CornerAdm C η)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3)

/-- **The object of type `10`**: `(p1CDom10 a₁, p1CMap10)`, a stable map of class `(3, δ₀)`
with five marked points. -/
def p1CObj10 {a₁ : ℂ} (ha0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2) : StableMap omS2 5 3 (C.δ 0) :=
  p1NObjM (C.δ 0) (p1CMap10 C.L κ β a₁ η) (p1cdZ10 (nodeSa_c a₁))
    (p1cdAdm10 (p1cdPar_c ha0 ha)) (h.reg10 hβ κ ha0 ha) (h.area10 hβ κ ha0 ha)

/-- **The object of type `01`**: `(p1CDom01 a₂, p1CMap01)`, a stable map of class `(3, δ₀)`
with five marked points. -/
def p1CObj01 {a₂ : ℂ} (ha0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2) : StableMap omS2 5 3 (C.δ 0) :=
  p1NObjM (C.δ 0) (p1CMap01 C.L κ β a₂ η) (p1cdZ01 (nodeSa_c a₂))
    (p1cdAdm01 (p1cdPar_c ha0 ha)) (h.reg01 hβ κ ha0 ha) (h.area01 hβ κ ha0 ha)

/-- **The object of type `11`**: `(p1CDom11 a₁ a₂, p1CMap11)`, a stable map of class `(3, δ₀)`
with five marked points on the sphere. -/
def p1CObj11 {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
    (ha₂ : ‖a₂‖ < 1 / 2) : StableMap omS2 5 3 (C.δ 0) :=
  p1NObjSphM ha0₁ ha₁ (C.δ 0) (p1CMap11 C.L κ β a₁ a₂ η) (p1cdW (nodeSa_c a₁) (nodeSa_c a₂))
    (p1cdW_injective (p1cdPar_c ha0₁ ha₁) (p1cdPar_c ha0₂ ha₂)) (by norm_num)
    (h.reg11 hβ κ ha0₁ ha₁ ha0₂ ha₂ ha0₁ ha₁) (h.area11 hβ κ ha0₁ ha₁ ha0₂ ha₂ ha0₁ ha₁)

variable {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2)

lemma p1CObj10_dom : (p1CObj10 h hβ κ ha0₁ ha₁).dom = p1CDom10 a₁ ha0₁ ha₁ := rfl

@[simp] lemma p1CObj10_u : (p1CObj10 h hβ κ ha0₁ ha₁).u = p1CMap10 C.L κ β a₁ η := rfl

lemma p1CObj01_dom : (p1CObj01 h hβ κ ha0₂ ha₂).dom = p1CDom01 a₂ ha0₂ ha₂ := rfl

@[simp] lemma p1CObj01_u : (p1CObj01 h hβ κ ha0₂ ha₂).u = p1CMap01 C.L κ β a₂ η := rfl

lemma p1CObj11_dom :
    (p1CObj11 h hβ κ ha0₁ ha₁ ha0₂ ha₂).dom = p1CDom11 a₁ a₂ ha0₁ ha₁ ha0₂ ha₂ := rfl

@[simp] lemma p1CObj11_u :
    (p1CObj11 h hβ κ ha0₁ ha₁ ha0₂ ha₂).u = p1CMap11 C.L κ β a₁ a₂ η := rfl

/-- The marked points of type `11` are the points `χ⁻¹(1/c₁), χ⁻¹(i/c₁), χ⁻¹(1), χ⁻¹(c₂),
χ⁻¹(-i c₂)`. -/
lemma p1CObj11_marked (i : Fin 5) :
    @Eq S2 ((p1CObj11 h hβ κ ha0₁ ha₁ ha0₂ ha₂).dom.marked i)
      (nodeU_chart.symm (p1cdV (nodeSa_c a₁) (nodeSa_c a₂) i)) := rfl

end Glued

/-! ## 3. Forgetting `σ₁, σ₂` -/

/-- The label `τ⁻¹ i` is the point `chain3Lab i`. -/
lemma p1co_lab_symm (τ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    p1cdLab τ (τ.symm i) = chain3Lab i := by
  rw [p1cdLab_apply, Equiv.apply_symm_apply]

/-- **The ghosts of the forgetful chain are stable**: `B` carries `z_k = e₀` and the nodal
points `±e₂`, `C` carries `z_i = e₀, z_j = e₁` and the nodal point `e₂`. -/
theorem p1co00F_ghost (τ : Equiv.Perm (Fin 3)) {v : Fin 3} (hv : v ≠ 0) (z : S2) :
    ¬ (p1CDom00F τ).IsUnstableComponent (NTSph.comp 2 v z) := by
  have hf := (p1CDom00F τ).special_finite
  have hn01 : pt 0 ≠ -pt 2 := pt_ne_neg 0
  have hn2 : pt 2 ≠ -pt 2 := pt_ne_neg 2
  have hm : ∀ i : Fin 3, (p1CDom00F τ).marked (τ.symm i) = chain3.X.marked (chain3Lab i) :=
    fun i => by
      change chain3.X.marked (p1cdLab τ (τ.symm i)) = _
      rw [p1co_lab_symm]
  fin_cases v
  · exact absurd rfl hv
  · exact (p1CDom00F τ).not_unstable_of_three hf _ (NTSph.comp 2 1 (pt 0))
      (NTSph.comp 2 1 (pt 2)) (NTSph.comp 2 1 (-pt 2)) (p1cd_comp_ne p1cd_pt02)
      (p1cd_comp_ne hn01) (p1cd_comp_ne hn2)
      ⟨Or.inl ⟨τ.symm 2, (hm 2).trans rfl⟩, p1cd_comp_mem_cc _ _ _⟩
      ⟨Or.inr ⟨_, p1cd00_node0, Sym2.mem_mk_right _ _⟩, p1cd_comp_mem_cc _ _ _⟩
      ⟨Or.inr ⟨_, p1cd00_node1, Sym2.mem_mk_left _ _⟩, p1cd_comp_mem_cc _ _ _⟩
  · exact (p1CDom00F τ).not_unstable_of_three hf _ (NTSph.comp 2 2 (pt 0))
      (NTSph.comp 2 2 (pt 1)) (NTSph.comp 2 2 (pt 2)) (p1cd_comp_ne p1cd_pt01)
      (p1cd_comp_ne p1cd_pt02) (p1cd_comp_ne p1cd_pt12)
      ⟨Or.inl ⟨τ.symm 0, (hm 0).trans rfl⟩, p1cd_comp_mem_cc _ _ _⟩
      ⟨Or.inl ⟨τ.symm 1, (hm 1).trans rfl⟩, p1cd_comp_mem_cc _ _ _⟩
      ⟨Or.inr ⟨_, p1cd00_node1, Sym2.mem_mk_right _ _⟩, p1cd_comp_mem_cc _ _ _⟩

/-- **The second sphere of the forgetful domain of type `10` is stable**: it carries
`z_i = e₀`, `z_j = e₁` and the node. -/
theorem p1co10F_ghost (τ : Equiv.Perm (Fin 3)) {c : ℂ} (hc : P1cdPar c) (y : S2) :
    ¬ ((p1CDom10c c hc).forgetMarked (p1cdLab τ)).IsUnstableComponent (Sum.inr y) := by
  have hm : ∀ i : Fin 3, ((p1CDom10c c hc).forgetMarked (p1cdLab τ)).marked (τ.symm i) =
      p1cdZ10 c (chain3Lab i) := fun i => by
    change p1cdZ10 c (p1cdLab τ (τ.symm i)) = _
    rw [p1co_lab_symm]
  exact ((p1CDom10c c hc).forgetMarked (p1cdLab τ)).not_unstable_of_three
    (NodalSurface.special_finite _) (Sum.inr y) (Sum.inr (pt 0)) (Sum.inr (pt 1))
    (Sum.inr (pt 2)) (fun e => p1cd_pt01 (Sum.inr_injective e))
    (fun e => p1cd_pt02 (Sum.inr_injective e)) (fun e => p1cd_pt12 (Sum.inr_injective e))
    ⟨Or.inl ⟨τ.symm 0, (hm 0).trans rfl⟩, inr_mem_connectedComponent y _⟩
    ⟨Or.inl ⟨τ.symm 1, (hm 1).trans rfl⟩, inr_mem_connectedComponent y _⟩
    ⟨Or.inr ⟨_, rfl, Sym2.mem_mk_right _ _⟩, inr_mem_connectedComponent y _⟩

/-- **The second sphere of the forgetful domain of type `01` is stable**: it carries
`z_k = e₀`, `z_i = χ⁻¹(1/c)`, `z_j = χ⁻¹(i/c)`. -/
theorem p1co01F_ghost (τ : Equiv.Perm (Fin 3)) {c : ℂ} (hc : P1cdPar c) (y : S2) :
    ¬ ((p1CDom01c c hc).forgetMarked (p1cdLab τ)).IsUnstableComponent (Sum.inr y) := by
  have hm : ∀ i : Fin 3, ((p1CDom01c c hc).forgetMarked (p1cdLab τ)).marked (τ.symm i) =
      p1cdZ01 c (chain3Lab i) := fun i => by
    change p1cdZ01 c (p1cdLab τ (τ.symm i)) = _
    rw [p1co_lab_symm]
  exact ((p1CDom01c c hc).forgetMarked (p1cdLab τ)).not_unstable_of_three
    (NodalSurface.special_finite _) (Sum.inr y) (Sum.inr (pt 0)) (Sum.inr (p1cdP c))
    (Sum.inr (p1cdQ c)) (fun e => hc.P_ne_pt0 (Sum.inr_injective e).symm)
    (fun e => hc.Q_ne_pt0 (Sum.inr_injective e).symm) (fun e => hc.P_ne_Q (Sum.inr_injective e))
    ⟨Or.inl ⟨τ.symm 2, (hm 2).trans rfl⟩, inr_mem_connectedComponent y _⟩
    ⟨Or.inl ⟨τ.symm 0, (hm 0).trans rfl⟩, inr_mem_connectedComponent y _⟩
    ⟨Or.inl ⟨τ.symm 1, (hm 1).trans rfl⟩, inr_mem_connectedComponent y _⟩

/-- **The forgetful domain of type `11` is stable**: a sphere with three marked points. -/
theorem p1co11F_stable (τ : Equiv.Perm (Fin 3)) {c₁ c₂ : ℂ} (h₁ : P1cdPar c₁) (h₂ : P1cdPar c₂)
    (y : S2) : ¬ ((p1CDom11c c₁ c₂ h₁ h₂).forgetMarked (p1cdLab τ)).IsUnstableComponent y :=
  p1nmSph_not_unstable (p1cdW c₁ c₂ ∘ p1cdLab τ)
    ((p1cdW_injective h₁ h₂).comp (p1cdLab τ).injective) le_rfl y

/-! ## 4. The forgetful objects -/

/-- **Type `00`: the components unstable after forgetting `σ₁, σ₂` carry positive area**: only
the main sphere `A` is unstable. -/
theorem p1CObj00_forget (τ : Equiv.Perm (Fin 3)) (d : ℝ) (u : chain3.X.S → S2)
    (hr : NTOCReg (T := chain3) d u) (har : P1coArea00 u) (x : chain3.X.S)
    (hx : ((p1CObj00 d u hr har).dom.forgetMarked (p1cdLab τ)).IsUnstableComponent x) :
    0 < (p1CObj00 d u hr har).dom.area omS2 (p1CObj00 d u hr har).u x := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := 2) x
  by_cases hv : v = 0
  · subst hv; exact har.main z
  · exact absurd hx (p1co00F_ghost τ hv z)

/-- **The forgetful object of type `00`**: `(chain3Dom τ, u)`, a stable map with three marked
points. -/
def p1CObj00F (τ : Equiv.Perm (Fin 3)) (d : ℝ) (u : chain3.X.S → S2)
    (hr : NTOCReg (T := chain3) d u) (har : P1coArea00 u) : StableMap omS2 3 3 d :=
  (p1CObj00 d u hr har).forgetMarked (p1cdLab τ) (p1CObj00_forget τ d u hr har)

lemma p1CObj00F_dom (τ : Equiv.Perm (Fin 3)) (d : ℝ) (u : chain3.X.S → S2)
    (hr : NTOCReg (T := chain3) d u) (har : P1coArea00 u) :
    (p1CObj00F τ d u hr har).dom = chain3Dom τ := rfl

section GluedF

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (h : P1CornerAdm C η)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3) (τ : Equiv.Perm (Fin 3))
  {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2)

/-- **Type `10`: only the first sphere is unstable after forgetting `σ₁, σ₂`**, and its area is
positive. -/
theorem p1CObj10_forget (x : S22)
    (hx : ((p1CObj10 h hβ κ ha0₁ ha₁).dom.forgetMarked (p1cdLab τ)).IsUnstableComponent x) :
    0 < (p1CObj10 h hβ κ ha0₁ ha₁).dom.area omS2 (p1CObj10 h hβ κ ha0₁ ha₁).u x := by
  rcases x with y | y
  · exact (h.area10 hβ κ ha0₁ ha₁).main y
  · exact absurd hx (p1co10F_ghost τ (p1cdPar_c ha0₁ ha₁) y)

/-- **Type `01`: only the first sphere is unstable after forgetting `σ₁, σ₂`**, and its area is
positive. -/
theorem p1CObj01_forget (x : S22)
    (hx : ((p1CObj01 h hβ κ ha0₂ ha₂).dom.forgetMarked (p1cdLab τ)).IsUnstableComponent x) :
    0 < (p1CObj01 h hβ κ ha0₂ ha₂).dom.area omS2 (p1CObj01 h hβ κ ha0₂ ha₂).u x := by
  rcases x with y | y
  · exact (h.area01 hβ κ ha0₂ ha₂).main y
  · exact absurd hx (p1co01F_ghost τ (p1cdPar_c ha0₂ ha₂) y)

/-- **Type `11`: no component is unstable after forgetting `σ₁, σ₂`.** -/
theorem p1CObj11_forget (x : S2)
    (hx : ((p1CObj11 h hβ κ ha0₁ ha₁ ha0₂ ha₂).dom.forgetMarked
      (p1cdLab τ)).IsUnstableComponent x) :
    0 < (p1CObj11 h hβ κ ha0₁ ha₁ ha0₂ ha₂).dom.area omS2
      (p1CObj11 h hβ κ ha0₁ ha₁ ha0₂ ha₂).u x :=
  absurd hx (p1co11F_stable τ (p1cdPar_c ha0₁ ha₁) (p1cdPar_c ha0₂ ha₂) x)

/-- **The forgetful object of type `10`.** -/
def p1CObj10F : StableMap omS2 3 3 (C.δ 0) :=
  (p1CObj10 h hβ κ ha0₁ ha₁).forgetMarked (p1cdLab τ) (p1CObj10_forget h hβ κ τ ha0₁ ha₁)

/-- **The forgetful object of type `01`.** -/
def p1CObj01F : StableMap omS2 3 3 (C.δ 0) :=
  (p1CObj01 h hβ κ ha0₂ ha₂).forgetMarked (p1cdLab τ) (p1CObj01_forget h hβ κ τ ha0₂ ha₂)

/-- **The forgetful object of type `11`**: a sphere with three marked points. -/
def p1CObj11F : StableMap omS2 3 3 (C.δ 0) :=
  (p1CObj11 h hβ κ ha0₁ ha₁ ha0₂ ha₂).forgetMarked (p1cdLab τ)
    (p1CObj11_forget h hβ κ τ ha0₁ ha₁ ha0₂ ha₂)

lemma p1CObj10F_dom : (p1CObj10F h hβ κ τ ha0₁ ha₁).dom = p1CDom10F τ a₁ ha0₁ ha₁ := rfl

lemma p1CObj01F_dom : (p1CObj01F h hβ κ τ ha0₂ ha₂).dom = p1CDom01F τ a₂ ha0₂ ha₂ := rfl

lemma p1CObj11F_dom :
    (p1CObj11F h hβ κ τ ha0₁ ha₁ ha0₂ ha₂).dom = p1CDom11F τ a₁ a₂ ha0₁ ha₁ ha0₂ ha₂ := rfl

end GluedF

end GWMemoir
