import GWMemoir.P1NSmInv19
import GWMemoir.P1NP312Inj

/-!
# The inverse chart map `Ψ_sm → N_s`: the section with a given glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69) and
Lemma 3.17 (pp. 72–74), for the inverse of the chart map `τ : N_s → Ψ_sm` of
`GWMemoir.P1NSmTo2`.

`p1np_eta_eq_sa` (`GWMemoir.P1NP312Inj`) shows that the glued map and the core condition
determine the section, for sections with readings at the node as in `P1NGluNeck` (which include
a bound `‖ζ‖ < 1`).  Here the readings are taken as `ζ = Γ_{· → e₂} η ⊔ η` on the whole of the two
spheres (`p1nfiZ`); the neck formula `p1ns_gl_neck` holds for it at height `≥ 1/2` without any
bound.  The argument of `p1np_eta_eq_sa` then applies to every pair of continuous matching
sections:

* **`p1nfi_eta_eq`**: equal glued maps and the core condition imply `η = η'`;
* **`p1nfi_eu_eq`**: two points of `E_{u₀}` fixed by `π_a` (`0 < |a| < a₁`) with equal glued maps
  are equal.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The readings at the node -/

section Glued

variable {β : ℝ → ℝ} {a : ℂ}

/-- The reading `Γ_{· → e₂} η ⊔ η` of a section of `twoSpheres` in the chart of `S²` at `e₂`. -/
def p1nfiZ (η : Section E2 twoSpheres) : twoSpheres.S → E2 :=
  Sum.elim (fun y => tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)))
    (fun y => η (Sum.inr y))

/-- **Equal glued maps have equal glued readings at height `≥ 1/2`**. -/
theorem p1nfi_G_eq {η η' : Section E2 twoSpheres}
    (hgl : ∀ y, p1NGl β a (p1NPre p1NLoc η) y = p1NGl β a (p1NPre p1NLoc η') y) {y : S2}
    (hy : 1 / 2 ≤ p1nsHt y) : nodeSec_G β a (p1nfiZ η) y = nodeSec_G β a (p1nfiZ η') y := by
  have e := hgl y
  rw [p1ns_gl_neck β a η (ζ := p1nfiZ η) (fun _ _ => rfl) (fun _ => rfl) hy,
    p1ns_gl_neck β a η' (ζ := p1nfiZ η') (fun _ _ => rfl) (fun _ => rfl) hy] at e
  have e2 := congrArg (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)) e
  rw [PartialEquiv.right_inv _ (by rw [S2_target]; trivial),
    PartialEquiv.right_inv _ (by rw [S2_target]; trivial)] at e2
  exact add_left_cancel e2

lemma p1nfi_ht_ep {s : ℝ} (hs : 0 ≤ s) (t : S1) :
    1 / 2 ≤ p1nsHt (nodeU_chart.symm (nodeU_ep (s, t))) := by
  have h := p1nfi_ht_neck (w := nodeU_ep (s, t)) (by
    rw [nodeU_norm_ep]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
  linarith

end Glued

/-! ## 2. Equal glued maps over `a ≠ 0` -/

section Eta

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **Equal glued maps and the core condition determine the section**, for the standard neck
charts with shifts `s₀ⱼ = 1`: if `(a, v)`, `(a, v')` (`0 < |a| < 1/2`) satisfy the core condition
`SaK`, `v`, `v'` represent continuous matching sections `η`, `η'` and
`⊕_a exp_{u₀}(η) = ⊕_a exp_{u₀}(η')`, then `η = η'`. -/
theorem p1nfi_eta_eq (h1 : ∀ j, A.s0 j = 1) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    {v v' : (blocks A δ h0 hmono) 0} (hK : SaK A δ h0 hmono hβ a v)
    (hK' : SaK A δ h0 hmono hβ a v') {η η' : Section E2 twoSpheres}
    (hc : IsContSection p1NFold η) (hc' : IsContSection p1NFold η')
    (hm : IsMatchingSection twoSpheres η) (hm' : IsMatchingSection twoSpheres η')
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v)
    (hr' : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η' v')
    (hgl : ∀ y, p1NGl β a (p1NPre p1NLoc η) y = p1NGl β a (p1NPre p1NLoc η') y) : η = η' := by
  obtain ⟨χ, hχs, hχ⟩ := p1nd_exists_cut hA
  have hR4 := four_lt_glLength ha0 ha
  have hpi := Real.pi_pos
  have hnode : s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) ∈ twoSpheres.nodes := rfl
  have hnx : nodeU_x ∈ twoSpheres.nodalPts := ⟨_, hnode, Sym2.mem_mk_left _ _⟩
  have hholX : A.hol (glNodeX A) = nodeChart (Sum.inl (pt 2)) := by rw [hA, glNodeX_spec]
  have hholY : A.hol (glNodeY A) = nodeChart (Sum.inr (pt 2)) := by rw [hA, glNodeY_spec]
  have hχx : ∀ p : HalfP, χ (nodeU_stdDisks.σx p) = 1 := by
    rintro ⟨⟨s, hs⟩, τ⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    rw [saU_σx s hs t, ← hholX]
    exact hχ.neck _ _ (by rw [h1]; change (1 : ℝ) ≤ s + 1; linarith [show (0 : ℝ) ≤ s from hs])
  have hχy : ∀ p : HalfN, χ (nodeU_stdDisks.σy p) = 1 := by
    rintro ⟨⟨s, hs⟩, τ⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    rw [saU_σy s hs t, ← hholY]
    exact hχ.neck _ _ (by rw [h1]; change (1 : ℝ) ≤ -s + 1; linarith [show s ≤ (0 : ℝ) from hs])
  have hX : ∀ η : Section E2 twoSpheres, ∀ p : HalfP,
      p1ndDown χ η (nodeU_stdDisks.σx p) = p1nfiZ η (nodeU_stdDisks.σx p) := by
    intro η p
    rw [p1ndDown, hχx p, one_smul]
    rfl
  have hY : ∀ η : Section E2 twoSpheres, ∀ p : HalfN,
      p1ndDown χ η (nodeU_stdDisks.σy p) = p1nfiZ η (nodeU_stdDisks.σy p) := by
    intro η p
    have e : nodeU_stdDisks.σy p =
        (Sum.inr (nodeU_chart.symm (nodeU_ep (-p.1.1, -p.2))) : S22) := rfl
    rw [p1ndDown, hχy p, one_smul, e]
    exact tangentCoordChange_self (mem_extChartAt_source _)
  have hpair : ∀ η : Section E2 twoSpheres,
      nodeU_pair nodeU_stdDisks (p1ndDown χ η) = nodeU_pair nodeU_stdDisks (p1nfiZ η) :=
    fun η => Prod.ext (funext fun p => hX η p) (funext fun p => hY η p)
  have hmd : ∀ η : Section E2 twoSpheres, IsMatchingSection twoSpheres η →
      IsMatchingSection twoSpheres (p1ndDown χ η) := by
    intro η hm x y hxy
    rw [p1ndDown_nodal hχ η ⟨_, hxy, Sym2.mem_mk_left x y⟩,
      p1ndDown_nodal hχ η ⟨_, hxy, Sym2.mem_mk_right x y⟩]
    exact hm x y hxy
  have hg : glue β (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks (p1ndDown χ η)) =
      glue β (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks (p1ndDown χ η')) := by
    rw [hpair η, hpair η']
    funext z
    rw [p1np_glue_eq hβ ha0 ha, p1np_glue_eq hβ ha0 ha]
    exact p1nfi_G_eq hgl (p1nfi_ht_ep z.1.2.1 z.2)
  have hKd : SaK A δ h0 hmono hβ a (p1ndThDown hχ δ h0 hmono hχs 0 v) := hK
  have hKd' : SaK A δ h0 hmono hβ a (p1ndThDown hχ δ h0 hmono hχs 0 v') := hK'
  have H := p1np_coord hβ hA h1 ha0 ha hKd hKd' (p1ndDown_cont hχs.continuous hχ hc)
    (p1ndDown_cont hχs.continuous hχ hc') (hmd η hm) (hmd η' hm')
    (p1ndDown_isRep hχ hA δ h0 hmono hχs hr) (p1ndDown_isRep hχ hA δ h0 hmono hχs hr') hg
  have hnode' : η nodeU_x = η' nodeU_x := by
    have e : p1ndDown χ η nodeU_x = p1ndDown χ η' nodeU_x :=
      (Module.finBasis ℝ E2).ext_elem fun k => by
        simpa only [Module.Basis.coord_apply] using (H k).1
    rwa [p1ndDown_nodal hχ η hnx, p1ndDown_nodal hχ η' hnx] at e
  funext z
  rcases nodeU_stdDisks.cases z with hz | rfl | rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rcases nodeSa_core_cases ⟨z, hz⟩ with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
    · obtain rfl : z = (Sum.inl p : S22) := congrArg Subtype.val e
      apply p1np_pre_inj
      have hfar : p = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) <
          ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) p‖ := by
        rcases (nodeSa_not_disc_iff p).1 hp with h | ⟨hn, hlt⟩
        · exact Or.inl h
        · refine Or.inr ?_
          rw [p1ng_norm_phi hn]
          have : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-2 * Real.pi) :=
            Real.exp_le_exp.2 (by nlinarith)
          linarith
      exact ((p1NGl_of_far hβ a _ hfar).symm.trans (hgl p)).trans (p1NGl_of_far hβ a _ hfar)
    · obtain rfl : z = (Sum.inr p : S22) := congrArg Subtype.val e
      change p1nfiZ η (Sum.inr p) = p1nfiZ η' (Sum.inr p)
      rw [p1np_ghost_core hβ ha0 ha (p1nfiZ η) hp, p1np_ghost_core hβ ha0 ha (p1nfiZ η') hp]
      refine p1nfi_G_eq hgl ?_
      have h2 := nodeSa_norm_core2 a hp
      have h3 : Real.exp (-2 * Real.pi * (glLength a + 1)) ≤ Real.exp (-2 * Real.pi) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h4 := p1nfi_ht_neck (w := nodeSa_c a * sig p) (by linarith)
      linarith
  · exact hnode'
  · exact (hm _ _ hnode).symm.trans (hnode'.trans (hm' _ _ hnode))
  · obtain ⟨⟨s, hs⟩, τ⟩ := p
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    have h : p1ndDown χ η (twoSpheres.polar (nodeChart (Sum.inl (pt 2))) (s + 1, t)) =
        p1ndDown χ η' (twoSpheres.polar (nodeChart (Sum.inl (pt 2))) (s + 1, t)) :=
      (Module.finBasis ℝ E2).ext_elem fun k => by
        simpa only [Module.Basis.coord_apply] using (H k).2.1 s hs t
    rw [← saU_σx s hs t, hX η, hX η'] at h
    have e : nodeU_stdDisks.σx (⟨s, hs⟩, (t : S1)) =
        (Sum.inl (nodeU_chart.symm (nodeU_ep (s, (t : S1)))) : S22) := rfl
    rw [e] at h ⊢
    exact p1np_tcc_inj (nodeSa_chi_symm_ne _) h
  · obtain ⟨⟨s, hs⟩, τ⟩ := p
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    have h : p1ndDown χ η (twoSpheres.polar (nodeChart (Sum.inr (pt 2))) (-s + 1, -t)) =
        p1ndDown χ η' (twoSpheres.polar (nodeChart (Sum.inr (pt 2))) (-s + 1, -t)) :=
      (Module.finBasis ℝ E2).ext_elem fun k => by
        simpa only [Module.Basis.coord_apply] using (H k).2.2 s hs t
    rw [← saU_σy s hs t, hY η, hY η'] at h
    have e : nodeU_stdDisks.σy (⟨s, hs⟩, (t : S1)) =
        (Sum.inr (nodeU_chart.symm (nodeU_ep (-s, -(t : S1)))) : S22) := rfl
    rw [e] at h ⊢
    exact h

end Eta

/-! ## 3. Points of `E_{u₀}` with a given glued map -/

section Eu

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **Two points of `E_{u₀}` fixed by `π_a` with equal glued maps are equal**, for
`0 < |a| < a₁` and the standard neck charts with shifts `s₀ⱼ = 1`. -/
theorem p1nfi_eu_eq (h1 : ∀ j, A.s0 j = 1) {a : ℂ} (ha0 : a ≠ 0) (haA : ‖a‖ < saA1 hG)
    {v v' : (p1NEuSc hA δ h0 hmono hD) 0}
    (hv : p1NProj hA δ h0 hmono hD hG hσ hβ a v = v)
    (hv' : p1NProj hA δ h0 hmono hD hG hσ hβ a v' = v')
    (hgl : ∀ y, p1NGl β a (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD v)) y =
      p1NGl β a (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD v')) y) : v = v' := by
  have hK := p1np_saK (hσ := hσ) (hβ := hβ) ha0 haA v hv
  have hK' := p1np_saK (hσ := hσ) (hβ := hβ) ha0 haA v' hv'
  obtain ⟨hc, hm, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD v
  obtain ⟨hc', hm', hr', -⟩ := p1NEta_spec hA δ h0 hmono hD v'
  have e := p1nfi_eta_eq hA δ h0 hmono hβ h1 ha0 (saA1_half hG haA) hK hK' hc hc' hm hm' hr hr'
    hgl
  rw [e] at hr
  exact Subtype.ext (secRep_unique (A := p1NAtlas A hA) hr hr')

end Eu

end GWMemoir
