import GWMemoir.P1Cls1
import GWMemoir.P1NN1
import GWMemoir.P1NCR
import GWMemoir.P1CptMain4

/-!
# Classification of the solutions of `Z̄_{0,3}(ℙ¹, [ℙ¹])`: normal forms off the small diagonal

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
Remark 4.10, for genus `0`, three marked points, `Q = S² = ℙ¹`, `J = jStd`: the solutions
`(S, j, M, D, u)` of `∂̄_J u = 0` of degree `1` whose three marked values are not all equal, at
the level of stable maps.

## Normal forms

* `P1ClsSmNF α p`: `α` is isomorphic to `(sphere3, M_p)`, `p ∈ Conf₃` (an isomorphism of the
  domain onto `sphere3` along which `u` is `M_p`);
* `P1ClsNNF α s c`: `α` is isomorphic to the centre `(p1NDom0 s, u_c)`, `u_c = M_c` on the main
  sphere and the constant `c₂` on the ghost (`p1NCentreU`), `c ∈ Conf₃`: a ghost bubble carrying
  the two marked points of the stratum `s`;
* `P1ClsNF α`: one of the two.

These are the solutions of degree `1` with the marked values off the small diagonal `Δ`: one
Möbius component, and at most one constant component.

## Main results

* **`p1cls_iso_of_nf`**: two stable maps in normal form with the same marked values are
  isomorphic (one smooth Möbius map: `M_p` is fixed by its values at `e₀, e₁, e₂`; a ghost bubble:
  the main components `M_c`, `M_{c'}` with `c₀ = c'₀`, `c₂ = c'₂` differ by the automorphism
  `μ_q ⊔ id` of the nodal domain, `p1nnDom`; the strata of different shapes have different
  marked values);
* `p1cls_nf_not_diag`: the marked values of a normal form are not all equal;
* **`p1cls_sm_chart`**: a holomorphic object `Ψ_sm(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))` of the
  smooth chart, `‖ξ‖ < min(p1SmRad, p1SecRad)`, is `(sphere3, M_p)`, in normal form
  (`p1_section_eq_zero`);
* **`p1cls_two_nf`**: classification of holomorphic maps from the two-sphere nodal domain
  `S² ⊔ S²` near a centre: for every holomorphic automorphism `Φ` there is `ε > 0` such that a
  map `u`, differentiable on both spheres, with `∂̄_{jStd} u = 0`, matching at the node, within
  `ε` of `Φ` on the main sphere and missing one point on the ghost, is `u_c` with
  `c = (u(e₀), u(e₁), u(e₂))` on the main sphere (`p1cls_mob_near`, `p1cls_const_of_ne`);
* **`p1cls_N0_nf`**: hence the holomorphic objects over `a = 0` of the ghost-bubble charts
  `p1NObj0 s d u`, under the same `C⁰` conditions, are in normal form;
* witnesses: `p1cls_smNF_mob`, `p1cls_NNF_centre`, `p1cls_two_nf_hyps`,
  `p1cls_sm_chart_hyps`.

The `C⁰` conditions of `p1cls_two_nf` (main component close to `M_c`, ghost component away from
one point) are what the small sections of the charts give; the sup bound of the sections of the
ghost-bubble charts in terms of the chart norm is not used here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Metric Filter

noncomputable section

namespace GWMemoir

/-! ## 1. Normal forms -/

section NF

variable {k : ℕ} {δ : ℝ}

/-- **The normal form of the smooth stratum**: an isomorphism of the domain of `α` onto
`sphere3` along which the map of `α` is the Möbius map `M_p`. -/
def P1ClsSmNF (α : StableMap omS2 3 k δ) (p : p1Conf3) : Prop :=
  ∃ f : α.dom.Iso sphere3, ∀ x, p1Mob p (f.φ x) = α.u x

/-- **The normal form of the ghost-bubble stratum `s`**: an isomorphism of the domain of `α` onto
the nodal domain `p1NDom0 s` along which the map of `α` is the centre `u_c` (`M_c` on the main
sphere, the constant `c₂` on the ghost). -/
def P1ClsNNF (α : StableMap omS2 3 k δ) (s : Fin 3) (c : p1Conf3) : Prop :=
  ∃ f : α.dom.Iso (p1NDom0 s), ∀ x, p1NCentreU c (f.φ x) = α.u x

/-- **The normal forms off the small diagonal**: smooth, or a ghost bubble. -/
def P1ClsNF (α : StableMap omS2 3 k δ) : Prop :=
  (∃ p, P1ClsSmNF α p) ∨ ∃ s c, P1ClsNNF α s c

/-- `(sphere3, M_p)` is in normal form. -/
theorem p1cls_smNF_mob (p : p1Conf3) (d : ℝ) : P1ClsSmNF (p1MobStableMap p d) p :=
  ⟨NodalSurface.Iso.refl _, fun _ => rfl⟩

/-- The centre `(p1NDom0 s, u_c)` is in normal form. -/
theorem p1cls_NNF_centre (s : Fin 3) (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi) :
    P1ClsNNF (p1NCentre s c d hd) s c :=
  ⟨NodalSurface.Iso.refl _, fun _ => rfl⟩

/-- Normal forms are carried by isomorphisms. -/
theorem P1ClsNF.of_iso {α β : StableMap omS2 3 k δ} (f : α.Iso β) (h : P1ClsNF β) :
    P1ClsNF α := by
  rcases h with ⟨p, g, hg⟩ | ⟨s, c, g, hg⟩
  · exact Or.inl ⟨p, f.φ.trans g, fun x => (hg _).trans (f.comm x)⟩
  · exact Or.inr ⟨s, c, f.φ.trans g, fun x => (hg _).trans (f.comm x)⟩

/-- The value vector of the marked values. -/
lemma p1cls_V_objEv (α : StableMap omS2 3 k δ) (i : Fin 3) :
    p1cptV (p1cmObjEv α) i = α.u (α.dom.marked i) := by
  fin_cases i <;> rfl

/-- **The marked values of the smooth normal form** are `p`. -/
theorem p1cls_smNF_val {α : StableMap omS2 3 k δ} {p : p1Conf3} (h : P1ClsSmNF α p) (i : Fin 3) :
    p1cptV (p1cmObjEv α) i = p1Pt p i := by
  obtain ⟨f, hf⟩ := h
  rw [p1cls_V_objEv, ← hf, f.marked]
  exact p1Mob_eval p i

theorem p1cls_smNF_ev {α : StableMap omS2 3 k δ} {p : p1Conf3} (h : P1ClsSmNF α p) :
    p1cmObjEv α = p.1 := by
  have e : ∀ i, p1cptV (p1cmObjEv α) i = p1cptV p.1 i := fun i =>
    (p1cls_smNF_val h i).trans (by fin_cases i <;> rfl)
  exact Prod.ext (e 0) (Prod.ext (e 1) (e 2))

/-- **The marked values of the ghost-bubble normal form**: `c₀` at the main label, `c₂` at the
two ghost labels. -/
theorem p1cls_NNF_val {α : StableMap omS2 3 k δ} {s : Fin 3} {c : p1Conf3}
    (h : P1ClsNNF α s c) :
    p1cptV (p1cmObjEv α) (p1NMain s) = c.1.1 ∧
      ∀ t, p1cptV (p1cmObjEv α) (p1NGhost s t) = c.1.2.2 := by
  obtain ⟨f, hf⟩ := h
  refine ⟨?_, fun t => ?_⟩
  · rw [p1cls_V_objEv, ← hf, f.marked, p1NDom0_marked_main, p1NCentreU_inl, p1Mob_eval]
    rfl
  · rw [p1cls_V_objEv, ← hf, f.marked]
    fin_cases t
    · exact (congrArg (p1NCentreU c) (p1NDom0_marked_ghost0 s)).trans (p1NCentreU_inr c _)
    · exact (congrArg (p1NCentreU c) (p1NDom0_marked_ghost1 s)).trans (p1NCentreU_inr c _)

/-- Two ghost-bubble value patterns of different strata force the main value to equal the
ghost value. -/
lemma p1cls_strata_eq {v : Fin 3 → S2} {s s' : Fin 3} (hss : s ≠ s') {a b a' b' : S2}
    (hm : v (p1NMain s) = a) (hg : ∀ t, v (p1NGhost s t) = b)
    (hm' : v (p1NMain s') = a') (hg' : ∀ t, v (p1NGhost s' t) = b') : a = b := by
  have g0 := hg 0; have g1 := hg 1; have g0' := hg' 0; have g1' := hg' 1
  clear hg hg'
  fin_cases s <;> fin_cases s' <;> simp [p1NMain, p1NGhost] at hss hm hm' g0 g1 g0' g1' <;>
    subst hm hm' g0 g0' <;>
    first
    | exact g1' | exact g1'.symm | exact g1.symm | exact g1 | exact g1.trans g1'.symm
    | exact g1'.trans g1 | exact g1'.symm.trans g1

/-- **The marked values of a normal form are not all equal.** -/
theorem p1cls_nf_not_diag {α : StableMap omS2 3 k δ} (h : P1ClsNF α) :
    ¬ P1cmDiag (p1cmObjEv α) := by
  intro hd
  have hv : ∀ i, p1cptV (p1cmObjEv α) i = (p1cmObjEv α).1 := by
    intro i; rw [p1cm_diag_eq hd]; fin_cases i <;> rfl
  rcases h with ⟨p, hp⟩ | ⟨s, c, hc⟩
  · exact p1cm_not_diag_of_conf (by rw [p1cls_smNF_ev hp]; exact p.2) hd
  · obtain ⟨hm, hg⟩ := p1cls_NNF_val hc
    exact c.2.2.1 ((hm.symm.trans (hv _)).trans ((hv (p1NGhost s 0)).symm.trans (hg 0)))

/-! ## 2. Isomorphisms between normal forms -/

/-- **Two smooth normal forms with the same `p` are isomorphic.** -/
theorem p1cls_iso_sm {α β : StableMap omS2 3 k δ} {p : p1Conf3} (hα : P1ClsSmNF α p)
    (hβ : P1ClsSmNF β p) : Nonempty (α.Iso β) := by
  obtain ⟨f, hf⟩ := hα
  obtain ⟨g, hg⟩ := hβ
  refine ⟨⟨f.trans g.symm, fun x => ?_⟩⟩
  rw [NodalSurface.Iso.trans_apply, ← hg, NodalSurface.Iso.apply_symm_apply, hf]

/-- `M_{c'}⁻¹ ∘ M_c` fixes `e₀` and `e₂` when `c₀ = c'₀` and `c₂ = c'₂`. -/
lemma p1cls_mobComp_fix {c c' : p1Conf3} (h0 : c.1.1 = c'.1.1) (h2 : c.1.2.2 = c'.1.2.2) :
    (p1MAutComp (p1MobAut c) (p1MobAut c').symm).φ (pt 0) = pt 0 ∧
      (p1MAutComp (p1MobAut c) (p1MobAut c').symm).φ (pt 2) = pt 2 := by
  constructor
  · change p1MobInv c' (p1Mob c (pt 0)) = pt 0
    rw [p1Mob_eval, p1Pt_zero, h0, ← p1Pt_zero, p1MobInv_eval]
  · change p1MobInv c' (p1Mob c (pt 2)) = pt 2
    rw [p1Mob_eval, p1Pt_two, h2, ← p1Pt_two, p1MobInv_eval]

/-- **The centres `u_c`, `u_{c'}` with `c₀ = c'₀`, `c₂ = c'₂` differ by `μ_q ⊔ id`**:
`u_{c'} ∘ (μ_q ⊔ id) = u_c` for `μ_q = M_{c'}⁻¹ ∘ M_c`. -/
theorem p1cls_centre_mu (s : Fin 3) {c c' : p1Conf3} (h0 : c.1.1 = c'.1.1)
    (h2 : c.1.2.2 = c'.1.2.2) :
    ∃ (q : S2) (hq0 : q ≠ pt 0) (hq2 : q ≠ pt 2),
      ∀ y : S22, p1NCentreU c' ((p1nnDom s q hq0 hq2).φ y) = p1NCentreU c y := by
  obtain ⟨f0, f2⟩ := p1cls_mobComp_fix h0 h2
  obtain ⟨hq0, hq2, hΦ⟩ := p1nn_holAut_eq_mu _ f0 f2
  refine ⟨_, hq0, hq2, fun y => ?_⟩
  rcases y with z | z
  · rw [p1nnDom_inl, p1NCentreU_inl, p1NCentreU_inl, ← hΦ]
    change p1Mob c' (p1MobInv c' (p1Mob c z)) = p1Mob c z
    rw [p1Mob_p1MobInv]
  · rw [p1nnDom_inr, p1NCentreU_inr, p1NCentreU_inr]
    exact h2.symm

/-- **Two ghost-bubble normal forms of one stratum with `c₀ = c'₀` and `c₂ = c'₂` are
isomorphic**, through `μ_q ⊔ id` on the nodal domain. -/
theorem p1cls_iso_N {α β : StableMap omS2 3 k δ} {s : Fin 3} {c c' : p1Conf3}
    (hα : P1ClsNNF α s c) (hβ : P1ClsNNF β s c') (h0 : c.1.1 = c'.1.1)
    (h2 : c.1.2.2 = c'.1.2.2) : Nonempty (α.Iso β) := by
  obtain ⟨f, hf⟩ := hα
  obtain ⟨g, hg⟩ := hβ
  obtain ⟨q, hq0, hq2, hD⟩ := p1cls_centre_mu s h0 h2
  refine ⟨⟨f.trans ((p1nnDom s q hq0 hq2).trans g.symm), fun x => ?_⟩⟩
  rw [NodalSurface.Iso.trans_apply, NodalSurface.Iso.trans_apply, ← hg,
    NodalSurface.Iso.apply_symm_apply, ← hf]
  exact hD _

/-- **Uniqueness off the small diagonal**: two stable maps of degree `1` in normal form with the
same marked values are isomorphic. -/
theorem p1cls_iso_of_nf {α β : StableMap omS2 3 k δ} (hα : P1ClsNF α) (hβ : P1ClsNF β)
    (he : p1cmObjEv α = p1cmObjEv β) : Nonempty (α.Iso β) := by
  have hv : ∀ i, p1cptV (p1cmObjEv α) i = p1cptV (p1cmObjEv β) i := fun i => by rw [he]
  rcases hα with ⟨p, hp⟩ | ⟨s, c, hc⟩ <;> rcases hβ with ⟨p', hp'⟩ | ⟨s', c', hc'⟩
  · have e : p = p' := Subtype.ext ((p1cls_smNF_ev hp).symm.trans (he.trans (p1cls_smNF_ev hp')))
    subst e
    exact p1cls_iso_sm hp hp'
  · exfalso
    obtain ⟨-, hg⟩ := p1cls_NNF_val hc'
    have e : p1Pt p (p1NGhost s' 0) = p1Pt p (p1NGhost s' 1) := by
      rw [← p1cls_smNF_val hp, ← p1cls_smNF_val hp, hv, hv, hg, hg]
    exact p1NGhost_ne s' (p1Pt_injective p e)
  · exfalso
    obtain ⟨-, hg⟩ := p1cls_NNF_val hc
    have e : p1Pt p' (p1NGhost s 0) = p1Pt p' (p1NGhost s 1) := by
      rw [← p1cls_smNF_val hp', ← p1cls_smNF_val hp', ← hv, ← hv, hg, hg]
    exact p1NGhost_ne s (p1Pt_injective p' e)
  · obtain ⟨hm, hg⟩ := p1cls_NNF_val hc
    obtain ⟨hm', hg'⟩ := p1cls_NNF_val hc'
    by_cases hss : s = s'
    · subst hss
      refine p1cls_iso_N hc hc' ?_ ?_
      · rw [← hm, ← hm', hv]
      · rw [← hg 0, ← hg' 0, hv]
    · exfalso
      refine c.2.2.1 (p1cls_strata_eq hss hm hg (v := p1cptV (p1cmObjEv α))
        (a' := c'.1.1) (b' := c'.1.2.2) ?_ fun t => ?_)
      · rw [hv]; exact hm'
      · rw [hv]; exact hg' t

end NF

/-! ## 3. The holomorphic objects of the smooth chart -/

section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The holomorphic objects of the smooth chart are the Möbius maps**: for `p ∈ Conf₃` and
`ξ ∈ H₀` with `‖ξ‖ < p1SmRad` and `‖ξ‖ < p1SecRad`, if `Ψ_sm(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))`
is `jStd`-holomorphic then `M_p ∘ ex_id(ξ) = M_p`; so `Ψ_sm(p, ξ)` is in normal form. -/
theorem p1cls_sm_chart (p : p1Conf3) (ξ : (p1H0 hA δ h0 hmono) 0)
    (hξ : ‖ξ‖ < p1SmRad hA δ h0 hmono) (hξ' : ‖ξ‖ < p1SecRad A) (d : ℝ)
    (hhol : (p1SmStableMap hA δ h0 hmono p ξ hξ d).IsHolomorphic jStd) :
    p1SmU hA δ h0 hmono p ξ = p1Mob p ∧
      P1ClsSmNF (p1SmStableMap hA δ h0 hmono p ξ hξ d) p := by
  set η := p1H0Sec hA δ h0 hmono ξ.1 with hη
  obtain ⟨hc, hr⟩ := p1H0Sec_spec hA δ h0 hmono ξ.1
  have hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Ex η) y := fun y =>
    (p1SmRad_spec hA δ h0 hmono η _ hc hr hξ y).1
  have hcr : sphere3.dbar jStd (p1Ex η) = 0 := by
    funext x
    have e := (p1MobAut p).symm.dbar_aut (p1SmU hA δ h0 hmono p ξ) x
    have h1 : sphere3.dbar jStd (p1SmU hA δ h0 hmono p ξ) x = 0 := hhol x
    rw [h1] at e
    have heq : (p1MobAut p).symm.φ ∘ p1SmU hA δ h0 hmono p ξ = p1Ex η := by
      funext y
      change p1MobInv p (p1Mob p (p1Ex η y)) = p1Ex η y
      rw [p1MobInv_p1Mob]
    rw [← heq]
    exact e.trans (ContinuousLinearMap.comp_zero _)
  have hz : ∀ i, η (pt i) = 0 := p1sm_sec_pt hA δ h0 hmono ξ
  have hsm : ∀ y : S2, ‖incD y (η y)‖ < p1HolEps := fun y => p1_small_of_norm_lt hc hr hξ' y
  have h0' : η = 0 := p1_section_eq_zero hsm hz hd hcr
  have hu : p1SmU hA δ h0 hmono p ξ = p1Mob p := by
    rw [p1SmU_eq_ex, ← hη, h0', p1Ex_zero]
    rfl
  exact ⟨hu, NodalSurface.Iso.refl _, fun x => by
    change p1Mob p x = p1SmU hA δ h0 hmono p ξ x
    rw [hu]⟩

/-- **The hypotheses of `p1cls_sm_chart` are met** at `ξ = 0`. -/
theorem p1cls_sm_chart_hyps (p : p1Conf3) (d : ℝ) :
    ‖(0 : (p1H0 hA δ h0 hmono) 0)‖ < p1SecRad A ∧
      (p1SmStableMap hA δ h0 hmono p 0 (p1SmStableMap_hyp hA δ h0 hmono) d).IsHolomorphic
        jStd := by
  refine ⟨by rw [norm_zero]; exact p1SecRad_pos A, ?_⟩
  rw [p1SmStableMap_zero]
  intro x
  change sphere3.dbar jStd (p1Mob p) x = 0
  have e := (p1MobAut p).dbar_aut (id : sphere3.S → S2) x
  have h1 : sphere3.dbar jStd (id : sphere3.S → S2) x = 0 := congrFun dbar_ncMU x
  rw [h1] at e
  exact e.trans (ContinuousLinearMap.comp_zero _)

end Sm

/-! ## 4. Holomorphic maps from the two-sphere nodal domain, and the objects over `a = 0` -/

section Two

/-- **Holomorphic maps from `S² ⊔ S²` near a centre are centres**: for every holomorphic
automorphism `Φ` of `S²` there is `ε > 0` such that every `u : S² ⊔ S² → S²`, differentiable on
both spheres, with `∂̄_{jStd} u = 0`, `u(e₂, main) = u(e₂, ghost)`, `d(u(y, main), Φ(y)) < ε` for
all `y` and missing one point on the ghost sphere, is `u_c` for `c = (u(e₀), u(e₁), u(e₂))` read
on the main sphere: Möbius on the main sphere, constant on the ghost. -/
theorem p1cls_two_nf (Φ : HolAutS2) : ∃ ε > 0, ∀ u : S22 → S2,
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ Sum.inl) y) →
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ Sum.inr) y) →
    (∀ x, twoSpheres.dbar jStd u x = 0) → u (Sum.inl (pt 2)) = u (Sum.inr (pt 2)) →
    (∀ y, dist (u (Sum.inl y)) (Φ.φ y) < ε) → (∃ p₀, ∀ y, u (Sum.inr y) ≠ p₀) →
      ∃ hc : p1clsTrip (u ∘ Sum.inl) ∈ p1Conf3,
        u = p1NCentreU ⟨p1clsTrip (u ∘ Sum.inl), hc⟩ := by
  obtain ⟨ε, hε, H⟩ := p1cls_mob_near Φ
  refine ⟨ε, hε, fun u hdl hdr hcr hm hcl hgh => ?_⟩
  have hcrl : sphere3.dbar jStd (u ∘ Sum.inl) = 0 := funext fun y =>
    (p1nc_dbar_inl u y).symm.trans (hcr _)
  have hcrr : sphere3.dbar jStd (u ∘ Sum.inr) = 0 := funext fun y =>
    (p1nc_dbar_inr u y).symm.trans (hcr _)
  obtain ⟨hc, hl⟩ := H (u ∘ Sum.inl) hdl hcrl hcl
  obtain ⟨p₀, hp₀⟩ := hgh
  have hconst := p1cls_const_of_ne hdr hcrr (p₀ := p₀) hp₀
  refine ⟨hc, funext fun x => ?_⟩
  rcases x with y | y
  · exact congrFun hl y
  · rw [p1NCentreU_inr]
    change (u ∘ Sum.inr) y = (u ∘ Sum.inl) (pt 2)
    rw [hconst y (pt 2)]
    exact hm.symm

/-- **The hypotheses of `p1cls_two_nf` are met** by every centre `u_c`, with `Φ = M_c`. -/
theorem p1cls_two_nf_hyps (c : p1Conf3) :
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NCentreU c ∘ Sum.inl) y) ∧
      (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NCentreU c ∘ Sum.inr) y) ∧
      (∀ x, twoSpheres.dbar jStd (p1NCentreU c) x = 0) ∧
      p1NCentreU c (Sum.inl (pt 2)) = p1NCentreU c (Sum.inr (pt 2)) ∧
      (∀ ε > (0 : ℝ), ∀ y, dist (p1NCentreU c (Sum.inl y)) ((p1MobAut c).φ y) < ε) ∧
      ∀ y, p1NCentreU c (Sum.inr y) ≠ -p1Pt c 2 := by
  refine ⟨fun y => (contMDiff_p1Mob_left c y).mdifferentiableAt (by simp),
    fun y => ((contMDiff_p1NCentreU c).comp ContMDiff.inr y).mdifferentiableAt (by simp),
    fun x => ?_, ?_, fun ε hε y => by
      rw [p1NCentreU_inl]; change dist (p1Mob c y) (p1Mob c y) < ε; rwa [dist_self],
    fun y => by rw [p1NCentreU_inr]; exact (p1cls_const_of_ne_hyps (p1Pt c 2)).2.2 y⟩
  · rcases x with y | y
    · refine (p1nc_dbar_inl _ y).trans ?_
      have e := (p1MobAut c).dbar_aut (id : sphere3.S → S2) y
      have h1 : sphere3.dbar jStd (id : sphere3.S → S2) y = 0 := congrFun dbar_ncMU y
      rw [h1] at e
      exact e.trans (ContinuousLinearMap.comp_zero _)
    · refine (p1nc_dbar_inr _ y).trans ?_
      have e : (p1NCentreU c ∘ Sum.inr : sphere3.S → S2) = fun _ : sphere3.S => p1Pt c 2 :=
        funext fun z => p1NCentreU_inr c z
      rw [e]
      exact congrFun (p1cls_dbar_const (p1Pt c 2)) y
  · rw [p1NCentreU_inl, p1NCentreU_inr, p1Mob_eval]

/-- **The holomorphic objects over `a = 0` of the ghost-bubble charts are in normal form**:
for every holomorphic automorphism `Φ` of `S²` there is `ε > 0` such that every object
`p1NObj0 s d u` (domain `p1NDom0 s`) that is `jStd`-holomorphic, with `u` differentiable on both
spheres, `d(u(y, main), Φ(y)) < ε` and `u` missing one point on the ghost, is in the normal form
of the stratum `s`, with `c = (u(e₀), u(e₁), u(e₂))` on the main sphere. -/
theorem p1cls_N0_nf (s : Fin 3) (Φ : HolAutS2) : ∃ ε > 0, ∀ (d : ℝ) (u : S22 → S2)
    (hr : P1NReg0 d u) (har : P1NArea0 u), (p1NObj0 s d u hr har).IsHolomorphic jStd →
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ Sum.inl) y) →
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ Sum.inr) y) →
    (∀ y, dist (u (Sum.inl y)) (Φ.φ y) < ε) → (∃ p₀, ∀ y, u (Sum.inr y) ≠ p₀) →
      ∃ hc : p1clsTrip (u ∘ Sum.inl) ∈ p1Conf3,
        P1ClsNNF (p1NObj0 s d u hr har) s ⟨p1clsTrip (u ∘ Sum.inl), hc⟩ := by
  obtain ⟨ε, hε, H⟩ := p1cls_two_nf Φ
  refine ⟨ε, hε, fun d u hr har hhol hdl hdr hcl hgh => ?_⟩
  obtain ⟨hc, hu⟩ := H u hdl hdr (fun x => hhol x) hr.matching hcl hgh
  exact ⟨hc, NodalSurface.Iso.refl _, fun x => (congrFun hu x).symm⟩

end Two


end GWMemoir
