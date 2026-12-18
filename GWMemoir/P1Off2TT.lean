import GWMemoir.P1Off2Dom
import GWMemoir.P1Glob2Trans

/-!
# The overlaps `(T_j, T_{j'})` and `(T_j, C_{s,j'})` over `a = 0`, without region conditions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75), for the charts `T` at `D₁₂₃` (`p1t1Unif`) and the
corner charts (`p1CornerUnif`) of `Z̄_{0,3}(ℙ¹, [ℙ¹])`, and for the family `P1GData2`
(`GWMemoir.P1Glob2Data`) with its fields `offTT`, `offTC` (`P1G2TransIn`).  No region condition
(`P1crsGhostFar`) and no condition between the centres is used.

## Two charts at `D₁₂₃` over `a = 0` (Lemmas 3.14–3.15)

The objects of `T` over `a = 0` are `(p1TripDom0F λ κ, u_x)`, `u_x = M_c ∘ exp_{u₀}(η_x)`
(`p1NMap0`), the stabilization points `σ₁ = inl e₀`, `σ₂ = inl e₁` forgotten.  For an isomorphism
of the objects of `x` (chart with `λ`, centre `c`) and `x'` (chart with `λ'`, centre `c'`),
**`p1off2_TT_zero`**: `a(x') = 0`, `κ = κ'`, and there are `q₀ ≠ q₁` on the main sphere,
`≠ e₂`, with

* `u_{x'}(inl y) = u_x(inl (M_{(q₀, q₁, e₂)} y))` on the main sphere,
* `u_{x'}(inr (S_{λ'/λ} y)) = u_x(inr y)` on the ghost (`S_μ : χ ↦ μχ`, `GWMemoir.P1Off2Dom`),
* `u_x(inl q₁) = c'₁`, and `u_x(inl q₀) = c'₀` when `η_{x'}(inl e₀) = 0` (the moved
  stabilization points; in the chart this holds by `P1TripObjE0`),
* `η_{x'}(inr y) = ex_{u₀}⁻¹(M_{c'}⁻¹ u_x(inr (S_{λ'/λ}⁻¹ y)))` (**`p1off2_TT_zero_eta`**).

So over `a = 0` the transition is `(λ, 0, η) ↦ (κ₀ + λ - κ₀', 0, η')`, `η'` the target
composition by `M_{c'}⁻¹ M_c` after the domain map `M_{(q₀, q₁, e₂)} ⊔ S_{λ'/λ}⁻¹`, with the
points `q₀, q₁` determined by the stabilization equations.  This is the form of
`p1nn_tau_zero_spec` (`GWMemoir.P1NN3`) for the ghost-bubble charts, with two moved points in
place of one, and with the fixed scaling `S_{λ'/λ}` on the ghost; for `λ' = λ` (in particular
for the charts `T` of one covering family taken with one `λ`, as in `p1cpt_cover_all`) the
domain map is the identity on the ghost, as for `p1nnDom`.

## A chart at `D₁₂₃` and a corner chart

**`p1off2_T_C_obj_type`**: an isomorphism of an object of `T` and an object of `C_{s'}` (any
labelling `τ_{s'}`) forces `a₂ ≠ 0`, `a = 0 ↔ a₁ = 0`, and over `a = 0` the cross-ratio relation
`κ/(κ - 1) = K_{s'}(c(a₂), 0)` (`p1off2_T0_C01_cr`).  So the overlap of `T` with a corner chart
is the union of a part over `a = 0` (the one-node stratum `D₁₂₃` of `T` against the corner
objects of type `01`) and a part of glued objects (`T` over `a ≠ 0` against type `11`).  The
part over `a = 0` is empty when `κ/(κ - 1)` stays outside the corner regions
(`P1crsGhostFar`, `p1off_coreT0_01`), but not in general (`p1off2_gap_not_C01` shows the
complement).

## Main results

* **`p1off2_TT_zero`**, **`p1off2_TT_zero_eta`**, on the uniformizers **`p1off2_TT_zero_unif`**,
  on `P1GData2` **`p1g2_TT_zero`**;
* **`p1off2_T_C_obj_type`**, on the uniformizers **`p1off2_T_C_overlap`**, on `P1GData2`
  **`p1g2_TC_overlap`**;
* witness: `p1off2_TT_zero_self` (an object with itself: `q₀ = e₀`, `q₁ = e₁`, `S_1 = id`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. A holomorphic automorphism fixing `e₂` is a Möbius map of its values at `e₀, e₁` -/

section MobFix

/-- **A `j`-holomorphic diffeomorphism `μ` of `S²` with `μ(e₂) = e₂`**: `μ⁻¹ = M_{(q₀, q₁, e₂)}`
for `q_i = μ⁻¹(e_i)`. -/
theorem p1off2_symm_eq_mob (μ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hol : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) μ x).comp (jStdMap x) =
      (jStdMap (μ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) μ x)) (h2 : μ (pt 2) = pt 2) :
    ∃ (h01 : μ.symm (pt 0) ≠ μ.symm (pt 1)) (h02 : μ.symm (pt 0) ≠ pt 2)
      (h12 : μ.symm (pt 1) ≠ pt 2),
      ∀ y, μ.symm y = p1Mob ⟨(μ.symm (pt 0), μ.symm (pt 1), pt 2), h01, h02, h12⟩ y := by
  have hs2 : μ.symm (pt 2) = pt 2 := by
    have := μ.symm_apply_apply (pt 2); rwa [h2] at this
  have hinj : Injective μ.symm := μ.symm.injective
  have h01 : μ.symm (pt 0) ≠ μ.symm (pt 1) := fun e => p1nn_pt01 (hinj e)
  have h02 : μ.symm (pt 0) ≠ pt 2 := fun e => p1nn_pt02 (hinj (e.trans hs2.symm))
  have h12 : μ.symm (pt 1) ≠ pt 2 := fun e => p1nn_pt12 (hinj (e.trans hs2.symm))
  refine ⟨h01, h02, h12, fun y => ?_⟩
  let I := (p1crsIso0 μ hol).symm
  let Φ : HolAutS2 :=
    { φ := μ.symm
      ψ := μ
      smooth_φ := μ.symm.contMDiff
      smooth_ψ := μ.contMDiff
      left := μ.apply_symm_apply
      right := μ.symm_apply_apply
      holo := fun y v => (congrArg (fun L => L v) (I.holo y)).symm }
  have e := p1Mob_unique ⟨(μ.symm (pt 0), μ.symm (pt 1), pt 2), h01, h02, h12⟩ Φ fun i => by
    fin_cases i
    · rfl
    · rfl
    · exact hs2
  exact congrFun e y

end MobFix

/-! ## 2. Two objects at `D₁₂₃` over `a = 0` -/

section TT

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {A' : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA' : IsStdNeck A'}
  {hD' : P1NDense hA' δ h0 hmono} {hG' : GlueCharts A'} {hσ' : P1NSigDisc A'}
  {hδ0' : 0 < δ 0} {β' : ℝ → ℝ} (hβ' : IsCutoff β')
  {c c' : p1Conf3} {r r' : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (h' : P1NFRad hA' δ h0 hmono hD' c' r') {l κ l' κ' : ℂ} (hl : P1TripLam l κ)
  (hl' : P1TripLam l' κ')

/-- The map `u_x = M_c ∘ exp_{u₀}(η_x)` of the object of `x` over `a = 0`. -/
abbrev p1off2U (hD : P1NDense hA δ h0 hmono) (c : p1Conf3) (v : (p1NEuSc hA δ h0 hmono hD) 0) :
    S22 → S2 :=
  p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD v)

/-- The data of an isomorphism of two objects at `D₁₂₃` over `a = 0`. -/
def P1off2TTRel (hD : P1NDense hA δ h0 hmono) (hD' : P1NDense hA' δ h0 hmono) (c c' : p1Conf3)
    (v : (p1NEuSc hA δ h0 hmono hD) 0) (v' : (p1NEuSc hA' δ h0 hmono hD') 0) {μ₀ : ℂ}
    (hμ₀ : μ₀ ≠ 0) : Prop :=
  ∃ (q₀ q₁ : S2) (h01 : q₀ ≠ q₁) (h02 : q₀ ≠ pt 2) (h12 : q₁ ≠ pt 2),
    (∀ y, p1off2U hD' c' v' (Sum.inl y) =
      p1off2U hD c v (Sum.inl (p1Mob ⟨(q₀, q₁, pt 2), h01, h02, h12⟩ y))) ∧
    (∀ y, p1off2U hD' c' v' (Sum.inr ((p1off2ScIso hμ₀).φ y)) = p1off2U hD c v (Sum.inr y)) ∧
    p1off2U hD c v (Sum.inl q₁) = p1Pt c' 1 ∧
    (p1NEta hA' δ h0 hmono hD' v' (Sum.inl (pt 0)) = 0 →
      p1off2U hD c v (Sum.inl q₀) = p1Pt c' 0)

/-- `forgetMarked` of equal stable maps. -/
lemma p1off2_forget_eq {m n k : ℕ} {d : ℝ} {α β : StableMap omS2 m k d} (e : α = β)
    (ι : Fin n ↪ Fin m)
    (hα : ∀ x, (α.dom.forgetMarked ι).IsUnstableComponent x → 0 < α.dom.area omS2 α.u x) :
    ∃ hβ, α.forgetMarked ι hα = β.forgetMarked ι hβ := by
  subst e; exact ⟨hα, rfl⟩

/-- **Two charts at `D₁₂₃` over `a = 0`** (Lemmas 3.14–3.15): an isomorphism of the objects of
`x` (`a = 0`) and `x'` gives `a(x') = 0`, `κ = κ'`, and the relation `P1off2TTRel`: the domain
map `M_{(q₀, q₁, e₂)} ⊔ S_{λ'/λ}⁻¹` with the moved stabilization points `q₀, q₁`. -/
theorem p1off2_TT_zero (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (x' : p1NO hA' δ h0 hmono hD' hG' hσ' hδ0' hβ' r') (ha : x.1.1 = 0)
    (f : (p1TripObjF hl h x).Iso (p1TripObjF hl' h' x')) :
    x'.1.1 = 0 ∧ κ = κ' ∧ P1off2TTRel hD hD' c c' x.1.2 x'.1.2 (p1off2_ratio_ne hl hl') := by
  obtain ⟨hiff, -⟩ := p1off_T_T_obj_type hβ hβ' h h' hl hl' x x' f
  have ha' := hiff.1 ha
  obtain ⟨hB, eB⟩ := p1off2_forget_eq (p1TripObj_of_zero hl h x ha) p1TripLab
    (p1TripObj_forget_stable hl h x)
  obtain ⟨hB', eB'⟩ := p1off2_forget_eq (p1TripObj_of_zero hl' h' x' ha') p1TripLab
    (p1TripObj_forget_stable hl' h' x')
  have key : ∀ (α α' : StableMap omS2 3 3 (δ 0)),
      α = (p1toObj0 hl (δ 0) (p1off2U hD c x.1.2) (h.zero x.1.2 (p1to_lt x)).1
        (h.zero x.1.2 (p1to_lt x)).2).forgetMarked p1TripLab hB →
      α' = (p1toObj0 hl' (δ 0) (p1off2U hD' c' x'.1.2) (h'.zero x'.1.2 (p1to_lt x')).1
        (h'.zero x'.1.2 (p1to_lt x')).2).forgetMarked p1TripLab hB' →
      α.Iso α' → κ = κ' ∧ P1off2TTRel hD hD' c c' x.1.2 x'.1.2 (p1off2_ratio_ne hl hl') := by
    rintro _ _ rfl rfl g
    let gφ : (p1TripDom0F l κ hl).Iso (p1TripDom0F l' κ' hl') := g.φ
    have hcomm : ∀ z, p1off2U hD' c' x'.1.2 (gφ.φ z) = p1off2U hD c x.1.2 z := g.comm
    obtain ⟨hκ, hgh⟩ := p1off2_T0_ghost hl hl' gφ
    obtain ⟨μ, hol, hμ2, hmain⟩ := p1off2_T0_main hl hl' gφ
    obtain ⟨h01, h02, h12, hmob⟩ := p1off2_symm_eq_mob μ hol hμ2
    have keyL : ∀ w, p1off2U hD' c' x'.1.2 (Sum.inl (μ w)) = p1off2U hD c x.1.2 (Sum.inl w) :=
      fun w => (congrArg (p1off2U hD' c' x'.1.2) (hmain w)).symm.trans (hcomm _)
    have keyR : ∀ w, p1off2U hD' c' x'.1.2 (Sum.inr ((p1off2ScIso (p1off2_ratio_ne hl hl')).φ w))
        = p1off2U hD c x.1.2 (Sum.inr w) :=
      fun w => (congrArg (p1off2U hD' c' x'.1.2) (hgh w)).symm.trans (hcomm _)
    have keyS : ∀ i, p1off2U hD c x.1.2 (Sum.inl (μ.symm (pt i))) =
        p1off2U hD' c' x'.1.2 (Sum.inl (pt i)) := fun i => by
      have := keyL (μ.symm (pt i)); rw [μ.apply_symm_apply] at this; exact this.symm
    refine ⟨hκ, μ.symm (pt 0), μ.symm (pt 1), h01, h02, h12, fun y => ?_, keyR, ?_,
      fun h0' => ?_⟩
    · have := keyL (μ.symm y); rw [μ.apply_symm_apply] at this; rw [← hmob y]; exact this
    · exact (keyS 1).trans (p1TripObj0_sigma_one (l := l') (κ := κ') c' x'.1.2)
    · exact (keyS 0).trans (p1TripObj0_sigma_zero (l := l') (κ := κ') c' h0')
  exact ⟨ha', key _ _ eB eB' f⟩

/-- **The section of the target point on the ghost**: under `P1off2TTRel`,
`η'(inr y) = ex_{u₀}⁻¹(M_{c'}⁻¹ u_x(inr (S_μ⁻¹ y)))`. -/
theorem p1off2_TT_zero_eta {v : (p1NEuSc hA δ h0 hmono hD) 0}
    {v' : (p1NEuSc hA' δ h0 hmono hD') 0} {μ₀ : ℂ} {hμ₀ : μ₀ ≠ 0}
    (H : P1off2TTRel hD hD' c c' v v' hμ₀) (y : S2) :
    p1NEta hA' δ h0 hmono hD' v' (Sum.inr y) =
      p1NLocInv (p1NFold (Sum.inr y))
        (p1MobInv c' (p1off2U hD c v (Sum.inr ((p1off2ScIso hμ₀).φ.symm y)))) := by
  obtain ⟨-, -, -, -, -, -, hgh, -, -⟩ := H
  have e := congrArg (p1MobInv c') (hgh ((p1off2ScIso hμ₀).φ.symm y))
  have e1 : (p1off2ScIso hμ₀).φ ((p1off2ScIso hμ₀).φ.symm y) = y :=
    (p1off2ScIso hμ₀).φ.apply_symm_apply y
  rw [e1] at e
  change p1MobInv c' (p1Mob c' (p1NPre p1NLoc (p1NEta hA' δ h0 hmono hD' v') (Sum.inr y))) = _
    at e
  rw [p1MobInv_p1Mob] at e
  rw [← e]
  exact (p1NLocInv_ex _ _).symm

/-- **Witness for `P1off2TTRel`**: a point and itself (`λ' = λ`, `c' = c`), with `q₀ = e₀`,
`q₁ = e₁` and `S_1 = id`. -/
theorem p1off2_TT_zero_self (v : (p1NEuSc hA δ h0 hmono hD) 0) :
    P1off2TTRel hD hD c c v v (one_ne_zero : (1 : ℂ) ≠ 0) := by
  refine ⟨pt 0, pt 1, p1nn_pt01, p1nn_pt02, p1nn_pt12, fun y => ?_, fun y => ?_, ?_,
    fun hη => p1TripObj0_sigma_zero (l := 1) (κ := -1) c hη⟩
  · have e : (⟨(pt 0, pt 1, pt 2), p1nn_pt01, p1nn_pt02, p1nn_pt12⟩ : p1Conf3) = p1Std :=
      Subtype.ext rfl
    rw [e, p1Mob_std]
  · exact congrArg (fun w => p1off2U hD c v (Sum.inr w)) (p1off2Sc_one y)
  · exact p1TripObj0_sigma_one (l := 1) (κ := -1) c v

end TT

/-! ## 3. A chart at `D₁₂₃` and a corner chart -/

section TC

variable (C : NTChart chain3 ntCentre3) {β' : ℝ → ℝ} (hβ' : IsCutoff β') {κ' : p1Conf3}
  {r' : ℝ} (hR : P1coRad C κ' r')
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A}
  {hδ0 : 0 < C.δ 0} {β : ℝ → ℝ} (hβ : IsCutoff β) {c : p1Conf3} {r : ℝ}
  (h : P1NFRad hA C.δ C.h0 C.hmono hD c r) {l κ : ℂ} (hl : P1TripLam l κ)

/-- **The strata of the overlap of `T` and `C_{s'}`, without a region condition**: an
isomorphism of the objects forces `a₂ ≠ 0` and `a = 0 ↔ a₁ = 0`; over `a = 0` (corner type
`01`) the ghost cross-ratios agree, `κ/(κ - 1) = K_{s'}(c(a₂), 0)`. -/
theorem p1off2_T_C_obj_type {s' : Fin 3} (x : p1NO hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ r)
    (q : p1coO C r') (f : (p1TripObjF hl h x).Iso (p1CObjF hR hβ' q (p1cdTau s'))) :
    q.1.1.2 ≠ 0 ∧ (x.1.1 = 0 ↔ q.1.1.1 = 0) ∧
      (x.1.1 = 0 → κ / (κ - 1) = p1crsK s' (nodeSa_c q.1.1.2) 0) := by
  have h₂ : q.1.1.2 ≠ 0 := by
    intro h₂
    obtain ⟨v, -, hv⟩ := p1crs_exists_third (show s' + 1 ≠ s' by fin_cases s' <;> decide)
    have hT : P1crsSame (p1TripObjF hl h x).dom s' v := by
      by_cases ha : x.1.1 = 0
      · rw [p1TripObjF_dom_zero hl h x ha]; exact p1crs_T0_same hl _ _
      · rw [p1TripObjF_dom_ne hl h x ha]; exact p1crs_TSa_same _ _ hl _ _
    exact p1crs_C_not_same (p1crs_objN2 hR hβ' q h₂) hv (P1crsSame.iso f.φ hT)
  have e := p1cd_nodes_ncard f.φ
  change (p1TripObjF hl h x).dom.nodes.ncard = (p1CObj hR hβ' q).dom.nodes.ncard at e
  have hcr : x.1.1 = 0 → q.1.1.1 = 0 → κ / (κ - 1) = p1crsK s' (nodeSa_c q.1.1.2) 0 := by
    intro ha h₁
    have eT := p1TripObjF_dom_zero hl h x ha
    have eC := p1CObj_dom_01 hR hβ' q h₁ h₂
    have key : ∀ (X : NodalSurface 3) (Y : NodalSurface 5), X = p1TripDom0F l κ hl →
        Y = p1CDom01 _ h₂ (p1co_half₂ q) →
        X.Iso (Y.forgetMarked (p1cdLab (p1cdTau s'))) →
          κ / (κ - 1) = p1crsK s' (nodeSa_c q.1.1.2) 0 := by
      intro X Y eX eY g
      subst eX eY
      exact p1off2_T0_C01_cr hl g
    exact key _ _ eT eC f.φ
  have hiff : x.1.1 = 0 ↔ q.1.1.1 = 0 := by
    constructor
    · intro ha
      by_contra h₁
      rw [p1TripObjF_dom_zero hl h x ha, p1CObj_dom_11 hR hβ' q h₁ h₂] at e
      have a1 : (p1TripDom0F l κ hl).nodes.ncard = 1 := Set.ncard_singleton _
      have b : (p1CDom11 _ _ h₁ (p1co_half₁ q) h₂ (p1co_half₂ q)).nodes.ncard = 0 :=
        p1cd11c_nodes_ncard _ _
      rw [a1, b] at e
      exact absurd e (by decide)
    · intro h₁
      by_contra ha
      rw [p1TripObjF_dom_ne hl h x ha, p1CObj_dom_01 hR hβ' q h₁ h₂] at e
      have a1 : (p1TripDomSaF x.1.1 l κ ha (p1to_half x) hl).nodes.ncard = 0 :=
        Set.ncard_empty _
      have b : (p1CDom01 _ h₂ (p1co_half₂ q)).nodes.ncard = 1 := p1cd01c_nodes_ncard _
      rw [a1, b] at e
      exact absurd e (by decide)
  exact ⟨h₂, hiff, fun ha => hcr ha (hiff.1 ha)⟩

end TC

/-! ## 4. On the uniformizers -/

section Unif

variable (CT : NTChart sphTree2 ntCentre2) (hle : P1NBLe CT) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (hE : P1TripObjE0 CT) (hT1 : ∀ j, (ntA2 CT).s0 j = 1)
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  (hRT : P1NFRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) c r)
  (hS : P1NSGSig (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) p1nsgD r)
  (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀) (hρ : 0 < ρ)
  {l' : ℂ} {Λ₁ : Set ℂ} (hΛ' : Λ₁ ⊆ {κ | P1TripLam l' κ}) {κ₁ : ℂ} {c' : p1Conf3} {r' ρ' : ℝ}
  (hRT' : P1NFRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) c' r')
  (hS' : P1NSGSig (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) p1nsgD r')
  (hΛo' : IsOpen Λ₁) (hκ' : κ₁ ∈ Λ₁) (hρ' : 0 < ρ')

/-- The point of `O` of the ghost-bubble atlas of a point of `T`. -/
abbrev p1off2Pt {Λ₀ : Set ℂ} {κ₀ : ℂ} {r ρ : ℝ}
    (z : p1t1O CT hβ Λ₀ κ₀ r ρ) :=
  p1toPt CT hle hβ (p1tuPt (p1t1In z)) (p1tuPt_lt (p1t1In z))

/-- **Two charts at `D₁₂₃` over `a = 0` on the uniformizers**: for an isomorphism of the objects
of `z ∈ T(λ, κ₀, c)` over `a = 0` and `z' ∈ T(λ', κ₁, c')`, `a(z') = 0`,
`κ₀ + λ(z) = κ₁ + λ(z')`, and `P1off2TTRel` with `μ = λ'/λ`. -/
theorem p1off2_TT_zero_unif (z : (p1t1Unif CT hle hβ hΛ hRT hS hE hT1 hΛo hκ hρ).O)
    (z' : (p1t1Unif CT hle hβ hΛ' hRT' hS' hE hT1 hΛo' hκ' hρ').O)
    (f : StableMap.Iso ((p1t1Unif CT hle hβ hΛ hRT hS hE hT1 hΛo hκ hρ).obj z).1
      ((p1t1Unif CT hle hβ hΛ' hRT' hS' hE hT1 hΛo' hκ' hρ').obj z').1)
    (ha : (p1off2Pt CT hle hβ z.down).1.1 = 0) :
    (p1off2Pt CT hle hβ z'.down).1.1 = 0 ∧ κ₀ + z.down.1.1.1 = κ₁ + z'.down.1.1.1 ∧
      P1off2TTRel (p1nb_dense CT) (p1nb_dense CT) c c' (p1off2Pt CT hle hβ z.down).1.2
        (p1off2Pt CT hle hβ z'.down).1.2
        (p1off2_ratio_ne (p1tuLam hΛ (p1t1In z.down)) (p1tuLam hΛ' (p1t1In z'.down))) :=
  p1off2_TT_zero hβ hβ hRT hRT' (p1tuLam hΛ (p1t1In z.down)) (p1tuLam hΛ' (p1t1In z'.down))
    _ _ ha f

variable (C₀ : NTChart chain3 ntCentre3) (hC1 : ∀ j, (p1gCC C₀ CT).A.s0 j = 1)
  (hL : (p1gCC C₀ CT).L = p1NLoc) {β' : ℝ → ℝ} (hβ' : IsCutoff β') {κ' : p1Conf3} {rC : ℝ}
  (hR : P1coRad (p1gCC C₀ CT) κ' rC) (hDC : P1csgRad (p1gCC C₀ CT) rC)

/-- **The overlap of `T` and `C_{s'}` on the uniformizers, without a region condition**:
`a₂(z') ≠ 0`, `a(z) = 0 ↔ a₁(z') = 0`, and over `a = 0`
`(κ₀ + λ)/(κ₀ + λ - 1) = K_{s'}(c(a₂), 0)`. -/
theorem p1off2_T_C_overlap (s' : Fin 3)
    (z : (p1t1Unif CT hle hβ hΛ hRT hS hE hT1 hΛo hκ hρ).O)
    (z' : (p1CornerUnif (p1gCC C₀ CT) hC1 hL hβ' hR hDC (p1cdTau s')).O)
    (f : StableMap.Iso ((p1t1Unif CT hle hβ hΛ hRT hS hE hT1 hΛo hκ hρ).obj z).1
      ((p1CornerUnif (p1gCC C₀ CT) hC1 hL hβ' hR hDC (p1cdTau s')).obj z').1) :
    (p1cuPt z'.down).1.1.2 ≠ 0 ∧
      ((p1off2Pt CT hle hβ z.down).1.1 = 0 ↔ (p1cuPt z'.down).1.1.1 = 0) ∧
      ((p1off2Pt CT hle hβ z.down).1.1 = 0 →
        (κ₀ + z.down.1.1.1) / (κ₀ + z.down.1.1.1 - 1) =
          p1crsK s' (nodeSa_c (p1cuPt z'.down).1.1.2) 0) :=
  p1off2_T_C_obj_type (p1gCC C₀ CT) hβ' hR hβ hRT (p1tuLam hΛ (p1t1In z.down)) _ _ f

end Unif

/-! ## 5. On the family `P1GData2` -/

section Glob

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC}

/-- **`(T_j, T_{j'})` over `a = 0` on `P1GData2`**: for `q` in the overlap with `a(q) = 0`, the
partner `τ q` has `a = 0`, `κT j + λ(q) = κT j' + λ(τ q)`, and `P1off2TTRel` with
`μ = lT j' / lT j`. -/
theorem p1g2_TT_zero (j j' : Fin nT) {q : (p1g2Psi D (.T j)).O}
    (hq : q ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.T j')))
    (ha : (p1off2Pt D.CT D.hle Neck.isCutoff_stdCutoff q.down).1.1 = 0) :
    (p1off2Pt D.CT D.hle Neck.isCutoff_stdCutoff
        (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) q).down).1.1 = 0 ∧
      D.κT j + q.down.1.1.1 =
        D.κT j' + (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) q).down.1.1.1 ∧
      P1off2TTRel (p1nb_dense D.CT) (p1nb_dense D.CT) (D.cT j) (D.cT j')
        (p1off2Pt D.CT D.hle Neck.isCutoff_stdCutoff q.down).1.2
        (p1off2Pt D.CT D.hle Neck.isCutoff_stdCutoff
          (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) q).down).1.2
        (p1off2_ratio_ne (p1tuLam (D.hΛT j) (p1t1In q.down))
          (p1tuLam (D.hΛT j') (p1t1In (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) q).down))) := by
  obtain ⟨f⟩ := p1nstTau_iso hq
  exact p1off2_TT_zero_unif D.CT D.hle Neck.isCutoff_stdCutoff D.hE D.hT1 (D.hΛT j) (D.hRT j)
    (D.hST j) (D.hΛo j) (D.hκT j) (D.hρT j) (D.hΛT j') (D.hRT j') (D.hST j') (D.hΛo j')
    (D.hκT j') (D.hρT j') _ _ f ha

/-- **`(T_j, C_{s,j'})` on `P1GData2`**: for `q` in the overlap, `a₂(τ q) ≠ 0`,
`a(q) = 0 ↔ a₁(τ q) = 0`, and over `a = 0` the ghost cross-ratio relation. -/
theorem p1g2_TC_overlap (j : Fin nT) (s : Fin 3) (j' : Fin nC) {q : (p1g2Psi D (.T j)).O}
    (hq : q ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.C s j'))) :
    (p1cuPt (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) q).down).1.1.2 ≠ 0 ∧
      ((p1off2Pt D.CT D.hle Neck.isCutoff_stdCutoff q.down).1.1 = 0 ↔
        (p1cuPt (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) q).down).1.1.1 = 0) ∧
      ((p1off2Pt D.CT D.hle Neck.isCutoff_stdCutoff q.down).1.1 = 0 →
        (D.κT j + q.down.1.1.1) / (D.κT j + q.down.1.1.1 - 1) =
          p1crsK s (nodeSa_c
            (p1cuPt (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) q).down).1.1.2) 0) := by
  obtain ⟨f⟩ := p1nstTau_iso hq
  exact p1off2_T_C_overlap D.CT D.hle Neck.isCutoff_stdCutoff D.hE D.hT1 (D.hΛT j) (D.hRT j)
    (D.hST j) (D.hΛo j) (D.hκT j) (D.hρT j) D.CC₀ D.hC1 D.hL Neck.isCutoff_stdCutoff
    (D.hRC s j') (D.hDC s j') s _ _ f

end Glob

end GWMemoir
