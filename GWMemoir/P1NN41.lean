import GWMemoir.P1NN40

/-!
# Two ghost-bubble charts of one stratum: the centres of two charts with the same outer values

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.15 and
Theorem 3.13 (the transitions between charts of the same type), for the ghost-bubble charts
`N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over `a = 0` the object of the centre `(0, 0)` of `N_s(c)` is the nodal map `M_c ⊔ c₂`.  The middle
value `c₁ = M_c(e₁)` only fixes the parametrization of the main sphere: if `c'₀ = c₀` and
`c'₂ = c₂`, then `M_{c'} = M_c ∘ μ_q` for `q = M_c⁻¹(c'₁)` (uniqueness of `M_{c'}`,
`GWMemoir.p1Mob_unique`), and the centres of `N_s(c)` and `N_s(c')` are isomorphic by the domain
map `D_q = μ_q ⊔ id` (**`p1nn_centre_iso`**), whatever the middle values `c₁ ≠ c'₁` are.  So the
overlap of `N_s(c)` and `N_s(c')` over `a = 0` contains the centre (**`p1nn_centre_mem_V`**), and
there `τ` moves the stabilization point to `q`, which is any point `≠ e₀, e₂` of the main sphere
as `c'₁` varies.

This bears on the families of charts: the transition over `a = 0` of `GWMemoir.P1NN15`–`P1NN39`
uses the shift `S = 1` of the polar coordinates and `|Λ − 1| ≤ 1/8` (`P1NNFam1`), i.e. a moved
point `q` near `e₁`.  Two ghost-bubble charts whose outer values `(c₀, c₂)` are close overlap over
`a = 0` whether or not their middle values are close in this sense.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Möbius maps with the same outer values -/

section Mob

/-- **`M_{c'} = M_c ∘ μ_q`** for `c'₀ = c₀`, `c'₂ = c₂` and `q = M_c⁻¹(c'₁)`. -/
theorem p1nn_mob_eq_comp {c c' : p1Conf3} (h0 : p1Pt c 0 = p1Pt c' 0)
    (h2 : p1Pt c 2 = p1Pt c' 2) :
    ∃ (hq0 : p1MobInv c (p1Pt c' 1) ≠ pt 0) (hq2 : p1MobInv c (p1Pt c' 1) ≠ pt 2), ∀ y,
      p1Mob c' y = p1Mob c (p1nnMu (p1MobInv c (p1Pt c' 1)) hq0 hq2 y) := by
  set q := p1MobInv c (p1Pt c' 1) with hqdef
  have hMq : p1Mob c q = p1Pt c' 1 := p1Mob_p1MobInv c _
  have h10 : p1Pt c' 1 ≠ p1Pt c' 0 := (p1Pt_injective c').ne (by decide)
  have h12 : p1Pt c' 1 ≠ p1Pt c' 2 := (p1Pt_injective c').ne (by decide)
  have hq0 : q ≠ pt 0 := fun e => h10 (by rw [← hMq, e, p1Mob_eval, h0])
  have hq2 : q ≠ pt 2 := fun e => h12 (by rw [← hMq, e, p1Mob_eval, h2])
  refine ⟨hq0, hq2, fun y => ?_⟩
  have hu := p1Mob_unique c' (p1MAutComp (p1MobAut (p1nnConf q hq0 hq2)) (p1MobAut c))
    fun i => by
      change p1Mob c (p1Mob (p1nnConf q hq0 hq2) (pt i)) = p1Pt c' i
      rw [p1Mob_eval]
      fin_cases i
      · exact (p1Mob_eval c 0).trans h0
      · exact hMq
      · exact (p1Mob_eval c 2).trans h2
  exact (congrFun hu y).symm

/-- **Witness**: for `c' = c`, the moved point is `e₁` and `μ_{e₁} = id`. -/
theorem p1nn_mob_eq_comp_witness (c : p1Conf3) : p1MobInv c (p1Pt c 1) = pt 1 :=
  p1MobInv_eval c 1

end Mob

/-! ## 2. The centres of the two charts -/

section Obj

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (s : Fin 3) {c c' : p1Conf3} {r r' : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (h' : P1NFRad hA δ h0 hmono hD c' r')

/-- At the point `0` of `E_{u₀}` the map of the chart is the centre `M_c ∘ u₀`. -/
lemma p1nnU0_zero (c : p1Conf3) (y : S22) :
    p1nnU0 c (0 : (p1NEuSc hA δ h0 hmono hD) 0) y = p1NCentreU c y := by
  change p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD 0) y = _
  rw [(p1NMap0_eta p1NLoc hA δ h0 hmono hD c 0).2.2]

/-- **The centres of two charts with the same outer values are isomorphic**: for `c'₀ = c₀`,
`c'₂ = c₂` the objects of `(0, 0)` in `N_s(c)` and in `N_s(c')` are isomorphic, by the domain
map `D_q`, `q = M_c⁻¹(c'₁)`. -/
theorem p1nn_centre_iso (he0 : p1Pt c 0 = p1Pt c' 0) (he2 : p1Pt c 2 = p1Pt c' 2) :
    Nonempty ((p1nfObj s h (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos)).Iso
      (p1nfObj s h' (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h'.pos))) := by
  obtain ⟨hq0, hq2, hM⟩ := p1nn_mob_eq_comp he0 he2
  refine (p1nn_iso_zero_iff s h h' _ _ rfl rfl).2 ⟨_, hq0, hq2, fun y => ?_⟩
  set D := (p1nnDom s (p1MobInv c (p1Pt c' 1)) hq0 hq2).φ with hDdef
  have key : p1NCentreU c' y = p1NCentreU c (D y) := by
    rcases y with y | y
    · rw [hDdef, p1nnDom_inl]
      exact hM y
    · rw [hDdef, p1nnDom_inr]
      change p1Mob c' (pt 2) = p1Mob c (pt 2)
      rw [p1Mob_eval, p1Mob_eval, he2]
  exact ((p1nnU0_zero (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) c' y).trans key).trans
    (p1nnU0_zero (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) c (D y)).symm

end Obj

/-! ## 3. The centre lies in the overlap -/

section Pair

variable {c c' : p1Conf3} {r r' : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h' : P1NFRad hA δ h0 hmono hD c' r') (hS' : P1NPSig hA δ h0 hmono hD r')
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  (hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i)

local notation "Φ₁" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φ₂" => p1nstN s h' hS' h1 hN' (haut := haut)

/-- **The centre of `N_s(c)` lies in the overlap with `N_s(c')`** when `c'₀ = c₀`, `c'₂ = c₂`, and
`τ` sends it to the centre of `N_s(c')`. -/
theorem p1nn_centre_mem_V (he0 : p1Pt c 0 = p1Pt c' 0) (he2 : p1Pt c 2 = p1Pt c' 2) :
    (ULift.up (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos) : (Φ₁).O) ∈ p1nstV Φ₁ Φ₂ ∧
      p1nstTau Φ₁ Φ₂ (ULift.up (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos)) =
        ULift.up (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h'.pos) := by
  obtain ⟨f⟩ := p1nn_centre_iso (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h' he0 he2
  refine ⟨⟨ULift.up (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h'.pos), ⟨f⟩⟩, ?_⟩
  exact (p1nstTau_eq_of_iso (Φ := Φ₁) (Φ₀ := Φ₂)
    (z := ULift.up (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h'.pos)) f).symm

end Pair

end GWMemoir
