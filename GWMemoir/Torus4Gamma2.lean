import GWMemoir.Torus4Gamma1

/-!
# The cross-ratio `γ : Z_{0,4}(T^{2n}) → M̄_{0,4} ≅ S²` on objects, and its invariance

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (p. 8: the map
from `Z` to the Deligne–Mumford space, through the stabilized domain), for genus `0` and four
marked points, read against the family of `GWMemoir.Torus4Glob`.

Every domain of `Z_{0,4}(T^{2n})` in the family is isomorphic to a normal form `S(κ)`,
`κ ∈ ℂ \ {0, 1}`, or to one of the three nodal domains `twoSpheres` relabelled by `σ_s`.  The
cross-ratio `γ` sends `S(κ)` to `χ⁻¹(κ) ∈ S²` and the nodal domain of `s` to `t4γEnd s`
(`e₂, -e₂, e₀`, the points `χ = 0, ∞, 1`).  It depends only on the isomorphism class of the
domain (`t4γDom_iso`), and it separates the isomorphism classes of the domains of the family
(`t4γDom_inj`): this is `M̄_{0,4} ≅ S²`.

## What is formalized

* `T4γIsDom`, **`t4γDom`**; **`t4γDom_iso`** (invariance under isomorphisms of noded Riemann
  surfaces), `t4γDom_sm` (`γ(S(κ)) = χ⁻¹(κ)`), `t4γDom_node` (`γ` of the nodal domain of `s` is
  its end), `t4γDom_rel` (`γ` of `S(κ)` relabelled by `σ_s` is `χ⁻¹(m_s κ)`),
  **`t4γDom_inj`**, `t4γDom_surj`.
* On `Z = t4gZCat`: **`t4γObj`**, **`t4γObj_mor`** (constant along morphisms), **`t4γOrbit`**
  on the orbit space `|Z|`; **`t4γ_sm`** (`γ ∘ Ψ_sm(κ, [ξ]) = χ⁻¹(κ)`), **`t4γ_node`**
  (`γ ∘ Ψ_{s, j}(a, η) = t4γNode s a`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The cross-ratio of a domain -/

section Dom

/-- The normal form `S(κ)`, `κ ∈ ℂ \ {0, 1}`. -/
local notation "SN" => torus4Dom torus4ΛStd torus4ΛStd_spec

/-- The nodal domain of the splitting `s`. -/
abbrev t4γNodal (s : Fin 3) : NodalSurface 4 := twoSpheres.relabelMarked (t4gSigma s)

/-- **The domains of the family**: isomorphic to a normal form `S(κ)` or to a nodal domain. -/
def T4γIsDom (X : NodalSurface 4) : Prop :=
  (∃ κ : torus4ΛStd, Nonempty (X.Iso (SN κ))) ∨ ∃ s : Fin 3, Nonempty (X.Iso (t4γNodal s))

open Classical in
/-- **The cross-ratio of a four-pointed domain**, as a point of `S² ≅ CP¹ ≅ M̄_{0,4}`: `χ⁻¹(κ)`
if the domain is isomorphic to `S(κ)`, the end `t4γEnd s` if it is isomorphic to the nodal domain
of `s` (and `e₀` otherwise). -/
def t4γDom (X : NodalSurface 4) : S2 :=
  if h : ∃ κ : torus4ΛStd, Nonempty (X.Iso (SN κ)) then nodeU_chart.symm (h.choose : ℂ)
  else if h' : ∃ s : Fin 3, Nonempty (X.Iso (t4γNodal s)) then t4γEnd h'.choose
  else pt 0

lemma t4γNodal_nodes_ne (s : Fin 3) : (t4γNodal s).nodes ≠ ∅ :=
  ne_of_mem_of_not_mem' (mem_singleton s(Sum.inl (pt 2), Sum.inr (pt 2))) (Set.notMem_empty _)

/-- No normal form is isomorphic to a nodal domain. -/
lemma t4γ_not_iso_sm_node {X : NodalSurface 4} {κ : torus4ΛStd} {s : Fin 3}
    (f : X.Iso (SN κ)) (g : X.Iso (t4γNodal s)) : False :=
  t4γNodal_nodes_ne s (t4g_iso_nodes_empty (f.symm.trans g) rfl)

lemma t4γ_sm_unique {X : NodalSurface 4} {κ κ' : torus4ΛStd} (f : X.Iso (SN κ))
    (g : X.Iso (SN κ')) : κ = κ' :=
  torus4Dom_iso_eq (f.symm.trans g)

lemma t4γ_node_unique {X : NodalSurface 4} {s s' : Fin 3} (f : X.Iso (t4γNodal s))
    (g : X.Iso (t4γNodal s')) : s = s' := by
  by_contra h
  exact t4g_not_iso_zero_zero h (f.symm.trans g)

/-- `γ(X) = χ⁻¹(κ)` when `X ≅ S(κ)`. -/
theorem t4γDom_of_iso_sm {X : NodalSurface 4} {κ : torus4ΛStd} (f : X.Iso (SN κ)) :
    t4γDom X = nodeU_chart.symm (κ : ℂ) := by
  have h : ∃ κ : torus4ΛStd, Nonempty (X.Iso (SN κ)) := ⟨κ, ⟨f⟩⟩
  rw [t4γDom, dif_pos h, t4γ_sm_unique h.choose_spec.some f]

/-- `γ(X)` is the end of `s` when `X` is isomorphic to the nodal domain of `s`. -/
theorem t4γDom_of_iso_node {X : NodalSurface 4} {s : Fin 3} (f : X.Iso (t4γNodal s)) :
    t4γDom X = t4γEnd s := by
  have h : ¬ ∃ κ : torus4ΛStd, Nonempty (X.Iso (SN κ)) :=
    fun ⟨_, ⟨g⟩⟩ => t4γ_not_iso_sm_node g f
  have h' : ∃ s : Fin 3, Nonempty (X.Iso (t4γNodal s)) := ⟨s, ⟨f⟩⟩
  rw [t4γDom, dif_neg h, dif_pos h', t4γ_node_unique h'.choose_spec.some f]

/-- **`γ(S(κ)) = χ⁻¹(κ)`**, the cross-ratio `κ` of `1, ∞, 0, κ`. -/
theorem t4γDom_sm (κ : torus4ΛStd) : t4γDom (SN κ) = nodeU_chart.symm (κ : ℂ) :=
  t4γDom_of_iso_sm (NodalSurface.Iso.refl _)

/-- **`γ` of the nodal domain of `s` is its end** `0, ∞, 1`. -/
theorem t4γDom_node (s : Fin 3) : t4γDom (t4γNodal s) = t4γEnd s :=
  t4γDom_of_iso_node (NodalSurface.Iso.refl _)

/-- **`γ` depends only on the isomorphism class of the domain.** -/
theorem t4γDom_iso {X Y : NodalSurface 4} (f : X.Iso Y) : t4γDom X = t4γDom Y := by
  by_cases h : ∃ κ : torus4ΛStd, Nonempty (Y.Iso (SN κ))
  · obtain ⟨κ, ⟨g⟩⟩ := h
    rw [t4γDom_of_iso_sm g, t4γDom_of_iso_sm (f.trans g)]
  by_cases h' : ∃ s : Fin 3, Nonempty (Y.Iso (t4γNodal s))
  · obtain ⟨s, ⟨g⟩⟩ := h'
    rw [t4γDom_of_iso_node g, t4γDom_of_iso_node (f.trans g)]
  have hX : ¬ ∃ κ : torus4ΛStd, Nonempty (X.Iso (SN κ)) :=
    fun ⟨κ, ⟨g⟩⟩ => h ⟨κ, ⟨f.symm.trans g⟩⟩
  have hX' : ¬ ∃ s : Fin 3, Nonempty (X.Iso (t4γNodal s)) :=
    fun ⟨s, ⟨g⟩⟩ => h' ⟨s, ⟨f.symm.trans g⟩⟩
  rw [t4γDom, t4γDom, dif_neg h, dif_neg h', dif_neg hX, dif_neg hX']

/-- **`γ` of `S(κ)` relabelled by `σ_s` is `χ⁻¹(m_s κ)`** (`t4gDomIso`). -/
theorem t4γDom_rel (s : Fin 3) (κ : torus4ΛStd) :
    t4γDom ((SN κ).relabelMarked (t4gSigma s)) = nodeU_chart.symm (t4gMs s κ) :=
  (t4γDom_iso (t4gDomIso s κ)).trans (t4γDom_sm _)

/-- **`γ` separates the isomorphism classes of the domains of the family** (`M̄_{0,4} ≅ S²`). -/
theorem t4γDom_inj {X Y : NodalSurface 4} (hX : T4γIsDom X) (hY : T4γIsDom Y)
    (h : t4γDom X = t4γDom Y) : Nonempty (X.Iso Y) := by
  rcases hX with ⟨κ, ⟨f⟩⟩ | ⟨s, ⟨f⟩⟩ <;> rcases hY with ⟨κ', ⟨g⟩⟩ | ⟨s', ⟨g⟩⟩
  · rw [t4γDom_of_iso_sm f, t4γDom_of_iso_sm g] at h
    have hk : κ = κ' := Subtype.ext (nodeU_chart_symm_injective h)
    subst hk
    exact ⟨f.trans g.symm⟩
  · rw [t4γDom_of_iso_sm f, t4γDom_of_iso_node g] at h
    exact absurd h (t4γEnd_ne s' (torus4ΛStd_spec κ κ.2).1 (torus4ΛStd_spec κ κ.2).2)
  · rw [t4γDom_of_iso_node f, t4γDom_of_iso_sm g] at h
    exact absurd h.symm (t4γEnd_ne s (torus4ΛStd_spec κ' κ'.2).1 (torus4ΛStd_spec κ' κ'.2).2)
  · rw [t4γDom_of_iso_node f, t4γDom_of_iso_node g] at h
    have hs : s = s' := t4γEnd_injective h
    subst hs
    exact ⟨f.trans g.symm⟩

/-- **Every point of `S²` is the cross-ratio of a domain of the family.** -/
theorem t4γDom_surj (w : S2) : ∃ X, T4γIsDom X ∧ t4γDom X = w := by
  by_cases h2 : w = -pt 2
  · exact ⟨t4γNodal 1, Or.inr ⟨1, ⟨NodalSurface.Iso.refl _⟩⟩, (t4γDom_node 1).trans h2.symm⟩
  set κ := nodeU_chart w
  have hw : nodeU_chart.symm κ = w := nodeSa_chi_symm_chi h2
  by_cases h0 : κ = 0
  · refine ⟨t4γNodal 0, Or.inr ⟨0, ⟨NodalSurface.Iso.refl _⟩⟩, (t4γDom_node 0).trans ?_⟩
    change pt 2 = w
    rw [← hw, h0, nodeSa_chi_symm_zero]
  by_cases h1 : κ = 1
  · refine ⟨t4γNodal 2, Or.inr ⟨2, ⟨NodalSurface.Iso.refl _⟩⟩, (t4γDom_node 2).trans ?_⟩
    change pt 0 = w
    rw [← hw, h1, nodeSa_chi_symm_one]
  refine ⟨SN ⟨κ, h0, h1⟩, Or.inl ⟨⟨κ, h0, h1⟩, ⟨NodalSurface.Iso.refl _⟩⟩, ?_⟩
  rw [t4γDom_sm]
  exact hw

end Dom

/-! ## 2. The cross-ratio on `Z_{0,4}(T^{2n})` -/

section Obj

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

local notation "ZC" => t4gZCat L hsq hskew As δs h0s hmonos c
local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos c
local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos c

/-- **The cross-ratio `γ` on the objects of `Z_{0,4}(T^{2n})`**: the cross-ratio of the
domain. -/
def t4γObj (α : (ZC).Obj) : S2 := t4γDom α.1.dom

/-- **`γ` is constant along the morphisms of `Z`** (memoir Theorem 1.8: `γ` descends to `|Z|`):
a morphism is an isomorphism of stable maps, whose domain part is an isomorphism of noded
Riemann surfaces. -/
theorem t4γObj_mor (φ : (ZC).Mor) :
    t4γObj L hsq hskew As δs h0s hmonos c ((ZC).toGroupoidStr.src φ) =
      t4γObj L hsq hskew As δs h0s hmonos c ((ZC).toGroupoidStr.tgt φ) :=
  t4γDom_iso ((subLabel _ _).iso φ).φ

/-- **`γ : |Z| → S²`** on the orbit space. -/
def t4γOrbit : (ZC).OrbitSpace → S2 :=
  Quotient.lift (t4γObj L hsq hskew As δs h0s hmonos c) (by
    rintro _ _ ⟨φ, rfl, rfl⟩
    exact t4γObj_mor L hsq hskew As δs h0s hmonos c φ)

@[simp] theorem t4γOrbit_π (α : (ZC).Obj) :
    t4γOrbit L hsq hskew As δs h0s hmonos c ((ZC).toGroupoidStr.π α) =
      t4γObj L hsq hskew As δs h0s hmonos c α := rfl

variable {L hsq hskew As δs h0s hmonos c}

/-- **`γ ∘ Ψ_sm(κ, [ξ]) = χ⁻¹(κ)`.** -/
theorem t4γ_sm (z : (PS).O) :
    t4γObj L hsq hskew As δs h0s hmonos c ((PS).obj z) = nodeU_chart.symm (z.1 : ℂ) := by
  obtain ⟨κ, x, rfl⟩ := t4g_torus4O_mk z
  exact t4γDom_sm κ

/-- Over `a ≠ 0` the domain of the object of the nodal chart `s` is `S(λ(a))` relabelled
by `σ_s`. -/
lemma t4γ_obj_dom_ne {s : Fin 3} {j : Fin N} (p : (PN s j).O) (h : p.down.1.1 ≠ 0) :
    ((PN s j).obj p).1.dom = (torus4Dom torus4ΛStd torus4ΛStd_spec
      ⟨t4gLam p.down.1.1, t4gLam_mem h (saQCore_half p.down)⟩).relabelMarked (t4gSigma s) := by
  rw [t4g_obj_dom, nodeGoodDom_ne (a := saQBallPt p.down) h]
  rfl

/-- **`γ ∘ Ψ_{s, j}(a, η) = t4γNode s a`**: the end of `s` over `a = 0`, `χ⁻¹(m_s(λ(a)))` over
`a ≠ 0`. -/
theorem t4γ_node {s : Fin 3} {j : Fin N} (p : (PN s j).O) :
    t4γObj L hsq hskew As δs h0s hmonos c ((PN s j).obj p) = t4γNode s p.down.1.1 := by
  by_cases h : p.down.1.1 = 0
  · unfold t4γObj
    rw [t4g_obj_dom_zero h, h, t4γNode_zero]
    exact t4γDom_node s
  · unfold t4γObj
    rw [t4γ_obj_dom_ne p h, t4γDom_rel, t4γNode_of_ne s h (saQCore_half p.down)]

/-- **The domains of `Z` are domains of the family.** -/
theorem t4γ_isDom (α : (ZC).Obj) : T4γIsDom α.1.dom := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 α.2
  rcases i with _ | ⟨s, j⟩
  · obtain ⟨⟨κ, x⟩, hx⟩ := hi
    rw [← hx]
    exact Or.inl ⟨κ, ⟨NodalSurface.Iso.refl _⟩⟩
  · obtain ⟨p, hp⟩ := hi
    have e : α = (PN s j).obj (ULift.up p) := Subtype.ext hp.symm
    rw [e]
    by_cases h : p.1.1 = 0
    · rw [t4g_obj_dom_zero (p := ULift.up p) h]
      exact Or.inr ⟨s, ⟨NodalSurface.Iso.refl _⟩⟩
    · rw [t4γ_obj_dom_ne (ULift.up p) h]
      exact Or.inl ⟨_, ⟨t4gDomIso s _⟩⟩

end Obj

end GWMemoir
