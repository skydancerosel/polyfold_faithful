import GWMemoir.P1BunT33

/-!
# The fibre map near a point: the ambient operators

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §2.6 (Theorem 2.55, p. 56), Lemma 3.17 (pp. 72–74) and Proposition 3.39 (p. 98): near a
point of the overlap of the chart at `(id, e₂)` on `S² ∪ S²` with the smooth chart, the fibre map
`NA` and its inverse `NB` of `GWMemoir.P1BunT20` are given by ambient maps `A(u, ζ)`, `B(u, w)`
which are sc-smooth in all variables on `[0]` and on `[1]`.

## Main results

* `p1bvL2_J`, `p1bvK2_J`: the coefficients at the node are complex linear;
* **`p1bvNA_anti`**, **`p1bvNB_anti`**: `NA` and `NB` map anti-linear forms to anti-linear forms;
* **`p1bv_local`**: near `u₀` there are such `A`, `B` with: `A` represents `NA`, `B` represents
  `NB`, `ρ_a B = B`,
  `B A = 1` on `{ρ_a ζ = ζ}` and `A B = 1`, at every parameter `u` with base data `P1Bu1Base`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Complex linearity and anti-linear forms -/

section Anti

variable {d : ℕ} {π : P1BvPar d} {s : Fin 3} {l : Fin d → ℝ} {η : Section E2 twoSpheres}
  {ξ : Section E2 sphere3} (H : P1Bu1Base (π.a l) s η (π.N l) ξ)

include H

/-- `L(y)⁻¹` is complex linear. -/
lemma p1bvNLi_J (y : S2) (v : E2) : p1bu1NLi (π.a l) s η (π.N l) ξ y (jStd.J y v) =
    jStd.J (p1bvw π s l η y) (p1bu1NLi (π.a l) s η (π.N l) ξ y v) := by
  set L := p1bu1NL (π.a l) s η (π.N l) ξ y
  set Li := p1bu1NLi (π.a l) s η (π.N l) ξ y
  have h1 : ∀ w, L (Li w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (p1bu1NL_Li H y)
  have h2 : ∀ w, Li (L w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (p1bu1NLi_L H y)
  have h3 : L (jStd.J (p1bvw π s l η y) (Li v)) = jStd.J y (L (Li v)) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T (Li v)) (p1bu1NL_J H y)
  rw [h1] at h3
  rw [← h3, h2]

/-- Where `χ ≠ 0` the glued map takes values in the chart at `e₂`. -/
lemma p1bv_w_src {y : S2} (h : p1bu1Chi (p1bvz π s l y) ≠ 0) :
    p1bvw π s l η y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
  p1bu1G_source η (by linarith [p1bu1Chi_ht h])

/-- `L₂ J₀ = j L₂`. -/
lemma p1bvL2_J (y : S2) (v : E2) :
    p1bvL2 π s l η ξ y (p1ncJ0 v) = jStd.J y (p1bvL2 π s l η ξ y v) := by
  change p1bu1Chi (p1bvz π s l y) • p1bu1NL (π.a l) s η (π.N l) ξ y
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bvw π s l η y) (p1bvw π s l η y) (p1ncJ0 v)) =
    jStd.J y (p1bu1Chi (p1bvz π s l y) • p1bu1NL (π.a l) s η (π.N l) ξ y
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bvw π s l η y) (p1bvw π s l η y) v))
  by_cases h : p1bu1Chi (p1bvz π s l y) = 0
  · rw [h, zero_smul, zero_smul, map_zero]
  · have e1 := congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bu1_tcc_J (p1bv_w_src H h))
    have e2 := congrArg (fun T : E2 →L[ℝ] E2 => T (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
      (p1bvw π s l η y) (p1bvw π s l η y) v)) (p1bu1NL_J H y)
    simp only [ContinuousLinearMap.comp_apply] at e1 e2
    rw [map_smul, e1]
    exact congrArg _ e2

/-- `K₂ j = J₀ K₂`. -/
lemma p1bvK2_J (y : S2) (v : E2) :
    p1bvK2 π s l η ξ y (jStd.J y v) = p1ncJ0 (p1bvK2 π s l η ξ y v) := by
  change (1 - (1 - p1bu1Chi (p1bvz π s l y) ^ 2) ^ 2) •
      tangentCoordChange 𝓘(ℝ, E2) (p1bvw π s l η y) (pt 2 : S2) (p1bvw π s l η y)
        (p1bu1NLi (π.a l) s η (π.N l) ξ y (jStd.J y v)) =
    p1ncJ0 ((1 - (1 - p1bu1Chi (p1bvz π s l y) ^ 2) ^ 2) •
      tangentCoordChange 𝓘(ℝ, E2) (p1bvw π s l η y) (pt 2 : S2) (p1bvw π s l η y)
        (p1bu1NLi (π.a l) s η (π.N l) ξ y v))
  by_cases h : p1bu1Chi (p1bvz π s l y) = 0
  · rw [h]; norm_num
  · rw [map_smul, p1bvNLi_J H]
    exact congrArg _ (p1nc_tcc_j (p1bv_w_src H h) _)

/-- `M⁻¹ j = j M⁻¹` where `χ ≠ 1`. -/
lemma p1bvMi_J {z : S2} (h : p1bu1Chi z ≠ 1) (v : E2) :
    Ring.inverse (p1bu1M η z) (jStd.J (p1bu1G (π.a l) η z) v) =
      jStd.J z (Ring.inverse (p1bu1M η z) v) := by
  have hG : p1bu1G (π.a l) η z = p1NLoc.ex ⟨z, η (Sum.inl z)⟩ :=
    p1bu1_gl_far isCutoff_stdCutoff H.ha _ (p1bu1Chi_ht' h).le
  have h1 : ∀ w, p1bu1M η z (Ring.inverse (p1bu1M η z) w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (Ring.mul_inverse_cancel _ (H.hU z))
  have h2 : ∀ w, Ring.inverse (p1bu1M η z) (p1bu1M η z w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (Ring.inverse_mul_cancel _ (H.hU z))
  have h3 : p1bu1M η z (jStd.J z (Ring.inverse (p1bu1M η z) v)) =
      jStd.J (p1NLoc.ex ⟨z, η (Sum.inl z)⟩) (p1bu1M η z (Ring.inverse (p1bu1M η z) v)) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T (Ring.inverse (p1bu1M η z) v))
      (p1NLoc.transport_comp_J jStd z (η (Sum.inl z)))
  rw [h1] at h3
  rw [hG, ← h3, h2]

/-- `M j = j M` where `χ ≠ 1`. -/
lemma p1bvM_J {z : S2} (h : p1bu1Chi z ≠ 1) (v : E2) :
    p1bu1M η z (jStd.J z v) = jStd.J (p1bu1G (π.a l) η z) (p1bu1M η z v) := by
  have hG : p1bu1G (π.a l) η z = p1NLoc.ex ⟨z, η (Sum.inl z)⟩ :=
    p1bu1_gl_far isCutoff_stdCutoff H.ha _ (p1bu1Chi_ht' h).le
  rw [hG]
  exact congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1NLoc.transport_comp_J jStd z (η (Sum.inl z)))

/-- **`NA F` is anti-linear** along the identity for `F` anti-linear along `(id, e₂)`. -/
theorem p1bvNA_anti {F : Form E2 twoSpheres}
    (hF : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X)) :
    IsAntiOff jStd sphere3 ncMU (p1bu1NA H F) := by
  rw [p1bvNA_eq H F, p1bvQf_eq]
  refine IsAntiOff.add (X := sphere3) (u := ncMU) jStd (fun y _ => ?_) fun y hy => ?_
  · change S2 at y
    set z := p1bvz π s l y with hz
    set v' : E2 → E2 := fun v => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsTh s (π.a l)) y v with hv'
    have hval : ∀ v : E2, p1bvMl (p1bvL1 π s l η ξ) (zwPull (p1nsTh s (π.a l))
        (p1bvMl incD (zwM (fun z => 1 - p1bu1Chi z) (zwSide Sum.inl F)))) y v =
        (1 - p1bu1Chi z ^ 2) • p1bu1NL (π.a l) s η (π.N l) ξ y
          (p1bu1M η z (F (Sum.inl z) (v' v))) := fun v => by
      rw [← p1bvL1_incD H y (F (Sum.inl z) (v' v))]
      change p1bvL1 π s l η ξ y (incD z ((1 - p1bu1Chi z) • F (Sum.inl z) (v' v))) = _
      rw [map_smul, map_smul]
    have hj : ∀ v : E2, v' (jStdMap y v) = jStdMap z (v' v) := fun v =>
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bu1_holo_Th s (π.a l) y)
    refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
    change jStd.J y (_ : E2) = -(_ : E2)
    have e2 := hval (jStdMap y v)
    refine (congrArg (jStd.J y) (hval v)).trans (Eq.trans ?_ (congrArg (fun r : E2 => -r) e2).symm)
    by_cases h : p1bu1Chi z = 1
    · rw [h]; simp
    · have hn : ∀ q ∈ sphTree2.X.nodes, (Sum.inl z : S2 ⊕ S2) ∉ q := by
        rw [p1bv_node_iff]
        intro q hq hzq
        have hz2 : z = pt 2 := by
          have hq' : q = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hq
          rw [hq'] at hzq
          rcases Sym2.mem_iff.1 hzq with e | e
          · exact Sum.inl_injective e
          · exact absurd e Sum.inl_ne_inr
        exact h (by rw [hz2]; exact p1nsCut_eq_one (by norm_num) (by rw [p1nsHt_pt2]; norm_num))
      have ha : jStd.J z (F (Sum.inl z) (v' v)) = -(F (Sum.inl z) (jStdMap z (v' v))) :=
        (congrArg (fun q : S2 => jStd.J q (F (Sum.inl z) (v' v))) (ntg4_fold_inl z).symm).trans
          (congrArg (fun T : E2 →L[ℝ] E2 => T (v' v)) (hF (Sum.inl z : S2 ⊕ S2) hn))
      have e3 := congrArg (fun T : E2 →L[ℝ] E2 => T (p1bu1M η z (F (Sum.inl z) (v' v))))
        (p1bu1NL_J H y)
      simp only [ContinuousLinearMap.comp_apply] at e3
      rw [map_smul, hj, ← neg_eq_iff_eq_neg.2 ha, map_neg, map_neg, smul_neg, neg_neg,
        p1bvM_J H h]
      exact congrArg _ e3.symm
  · have h := p1bu1Hat_isAntiOff (s := s) (c0' := (0 : E2)) _ H.ha (p1bvQf_anti hF) y hy
    rw [NodalSurface.mem_antiLinearForms] at h ⊢
    intro v
    have h' : p1ncJ0 (p1bu1Hat s (π.a l) (p1bvQf F) y v) =
        -(p1bu1Hat s (π.a l) (p1bvQf F) y (sphere3.j.J y v)) := h v
    change jStd.J y (p1bvL2 π s l η ξ y (p1bu1Hat s (π.a l) (p1bvQf F) y v)) =
      -(p1bvL2 π s l η ξ y (p1bu1Hat s (π.a l) (p1bvQf F) y (sphere3.j.J y v)))
    exact ((p1bvL2_J H y _).symm.trans (congrArg (p1bvL2 π s l η ξ y) h')).trans (map_neg _ _)

/-- `K₂ ϖ` is anti-linear for `J₀`. -/
lemma p1bvK2_anti {ϖ : Form E2 sphere3} (h : IsAntiOff jStd sphere3 ncMU ϖ) :
    IsAntiOff p1bvJ0 sphere3 (fun _ => (0 : E2)) (p1bvMl (p1bvK2 π s l η ξ) ϖ) := by
  intro y hy
  have h1 := h y hy
  rw [NodalSurface.mem_antiLinearForms] at h1 ⊢
  intro v
  have h' : jStd.J y (ϖ y v) = -(ϖ y (sphere3.j.J y v)) := h1 v
  change p1ncJ0 (p1bvK2 π s l η ξ y (ϖ y v)) = -(p1bvK2 π s l η ξ y (ϖ y (sphere3.j.J y v)))
  exact ((p1bvK2_J H y (ϖ y v)).symm.trans (congrArg (p1bvK2 π s l η ξ y) h')).trans (map_neg _ _)

/-- `T retr (Θ_a⁻¹)^*(K₁ ϖ)` is anti-linear along the identity. -/
lemma p1bvK1_anti {ϖ : Form E2 sphere3} (h : IsAntiOff jStd sphere3 ncMU ϖ) :
    IsAntiOff jStd sphere3 ncMU (p1bvMl retrD (zwPull (p1nseThi s (π.a l))
      (p1bvMl (p1bvK1 π s l η ξ) ϖ))) := by
  intro z hz
  change S2 at z
  set y : S2 := p1nseThi s (π.a l) z with hy
  have hzy : p1bvz π s l y = z := p1nsTh_p1nseThi s (π.a l) z
  set v' : E2 → E2 := fun v => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nseThi s (π.a l)) z v
  have hval : ∀ v : E2, p1bvMl retrD (zwPull (p1nseThi s (π.a l))
      (p1bvMl (p1bvK1 π s l η ξ) ϖ)) z v = (1 - p1bu1Chi z ^ 2) •
        Ring.inverse (p1bu1M η z) (p1bu1NLi (π.a l) s η (π.N l) ξ y (ϖ y (v' v))) := fun v => by
    change retrD z ((1 - p1bu1Chi (p1bvz π s l y) ^ 2) • incD (p1bvz π s l y)
      (Ring.inverse (p1bu1M η (p1bvz π s l y)) (p1bu1NLi (π.a l) s η (π.N l) ξ y
        (ϖ y (v' v))))) = _
    rw [hzy, map_smul, retrD_incD]
  have hj : ∀ v : E2, v' (jStdMap z v) = jStdMap y (v' v) := fun v =>
    congrArg (fun T : E2 →L[ℝ] E2 => T v)
      (zr_holo_symm (X := sphere3) (N := p1nsTh s (π.a l)) (p1bu1_holo_Th s (π.a l)) z)
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  change jStd.J z (_ : E2) = -(_ : E2)
  refine (congrArg (jStd.J z) (hval v)).trans (Eq.trans ?_
    (congrArg (fun r : E2 => -r) (hval (jStdMap z v))).symm)
  by_cases hχ : p1bu1Chi z = 1
  · rw [hχ]; simp
  · have ha : jStd.J y (ϖ y (v' v)) = -(ϖ y (jStdMap y (v' v))) :=
      congrArg (fun T : E2 →L[ℝ] E2 => T (v' v)) (h y fun q hq => absurd hq (notMem_empty q))
    rw [map_smul, hj, ← neg_eq_iff_eq_neg.2 ha, map_neg, map_neg, smul_neg, neg_neg,
      p1bvNLi_J H]
    have e : p1bvw π s l η y = p1bu1G (π.a l) η z := congrArg (p1bu1G (π.a l) η) hzy
    rw [e]
    exact congrArg _ (p1bvMi_J H hχ _).symm

/-- `NB ϖ = U Spl(K₂ ϖ) + ((1 - χ²) T retr (Θ_a⁻¹)^*(K₁ ϖ), 0)`. -/
lemma p1bvNB_eq' (ϖ : Form E2 sphere3) :
    p1bu1NB H ϖ = p1bvUf (p1bu1Spl s (π.a l) (p1bvMl (p1bvK2 π s l η ξ) ϖ)) +
      p1bvEf (zwPull (p1nseThi s (π.a l)) (p1bvMl (p1bvK1 π s l η ξ) ϖ)) := by
  rw [p1bvNB_eq H ϖ, p1bvUf_eq]
  rfl

omit H in
/-- `((1 - χ²) T retr ζ, 0)` is anti-linear when `T retr ζ` is. -/
lemma p1bvEf_anti {ζ : Form E3 sphere3} (h : IsAntiOff jStd sphere3 ncMU (p1bvMl retrD ζ)) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (p1bvEf ζ : Form E2 sphTree2.X) := by
  intro x _
  change S2 ⊕ S2 at x
  rcases x with z | w
  · have h1 := h z fun q hq => absurd hq (notMem_empty q)
    have h2 : (1 - p1bu1Chi z ^ 2) • p1bvMl retrD ζ z ∈
        sphere3.antiLinearForms jStd (ncMU z) z := Submodule.smul_mem _ _ h1
    have e : ntCentre2.fold (Sum.inl z : S2 ⊕ S2) = ncMU z := ntg4_fold_inl z
    exact (congrArg (fun q : S2 => (1 - p1bu1Chi z ^ 2) • p1bvMl retrD ζ z ∈
      sphere3.antiLinearForms jStd q z) e).mpr h2
  · exact Submodule.zero_mem _

/-- **`NB ϖ` is anti-linear** along `(id, e₂)` for `ϖ` anti-linear along the identity. -/
theorem p1bvNB_anti {ϖ : Form E2 sphere3} (h : IsAntiOff jStd sphere3 ncMU ϖ) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (p1bu1NB H ϖ : Form E2 sphTree2.X) := by
  rw [p1bvNB_eq' H ϖ]
  exact IsAntiOff.add (X := sphTree2.X) (u := ntCentre2.fold) jStd
    (p1bvUf_anti (p1bu1Spl_isAntiOff (s := s) (c0 := (0 : E2)) _ (p1bvK2_anti H h)))
    (p1bvEf_anti (p1bvK1_anti H h))

end Anti

/-! ## 2. The operators near a point -/

section Loc

/-- `NA` does not depend on the name of `a`. -/
lemma p1bvNA_cast {a a' : ℂ} (h : a = a') {s : Fin 3} {η : Section E2 twoSpheres} {N : HolAutS2}
    {ξ : Section E2 sphere3} (H : P1Bu1Base a s η N ξ) (H' : P1Bu1Base a' s η N ξ)
    (F : Form E2 twoSpheres) : p1bu1NA H F = p1bu1NA H' F := by
  subst h; rfl

/-- `NB` does not depend on the name of `a`. -/
lemma p1bvNB_cast {a a' : ℂ} (h : a = a') {s : Fin 3} {η : Section E2 twoSpheres} {N : HolAutS2}
    {ξ : Section E2 sphere3} (H : P1Bu1Base a s η N ξ) (H' : P1Bu1Base a' s η N ξ)
    (ϖ : Form E2 sphere3) : p1bu1NB H ϖ = p1bu1NB H' ϖ := by
  subst h; rfl

variable (C : NTChart sphTree2 ntCentre2)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
  {W : ScBanach} {d : ℕ} (π : P1BvPar d) (s : Fin 3)

/-- The family of the projections `ρ_a` of the chart. -/
abbrev p1bvΦ : P1FibFam ℂ := p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam C)

local notation "FS" => s2FibSc jStd hAs δs h0s hmonos
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **The fibre map near a point is given by ambient maps**, sc-smooth in all variables on `[0]`
and on `[1]`: at every parameter `u` near `u₀` with base data `(η, N, ξ)`, `ξ` represented by
`(m u).2` and `N = π.N (m u).1`, the map `A(u)` represents `NA`, `B(u)` represents `NB`,
`ρ_a B(u) = B(u)`,
`B(u) A(u) = 1` on `{ρ_a ζ = ζ}` and `A(u) B(u) = 1`. -/
theorem p1bv_local (GS : GlueData As) (h1 : ∀ o, C.A.s0 o = 1) {u₀ : (parDom ℂ W) 0}
    {G : Set ((parDom ℂ W) 0)}
    (hG : IsOpen G) (hu₀ : u₀ ∈ G) {m : (parDom ℂ W) 0 → (p1buCX As d δs h0s hmonos) 0}
    (hm : IsScSmooth (E := parDom ℂ W) (F := p1buCX As d δs h0s hmonos) G m)
    {ξ₀ : Section E2 sphere3} {η₀ : Section E2 twoSpheres} (hc₀ : IsContSection ncMU ξ₀)
    (hr₀ : IsRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ξ₀ (m u₀).2)
    (hl₀ : (m u₀).1 ≠ 0)
    (hsm : ∀ᶠ l : Fin d → ℝ in 𝓝 ((m u₀).1 : Fin d → ℝ), π.SmAt l)
    (hau : π.a ((m u₀).1 : Fin d → ℝ) = u₀.1)
    (H₀ : P1Bu1Base (π.a ((m u₀).1 : Fin d → ℝ)) s η₀ (π.N ((m u₀).1 : Fin d → ℝ)) ξ₀)
    (hxc : ∀ i, ∀ p ∈ closedDisc, (p1bvPl (As.center i) (As.ε i) p, p1bvRd As ξ₀ i p) ∈
      s2Good jStd (As.center i)) :
    ∃ G' : Set ((parDom ℂ W) 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧
      ∃ D : P1Bu1Loc (p1bvΦ C) (FS) (W := W) G', ∀ u ∈ G',
        ∀ (ξ : Section E2 sphere3) (η : Section E2 twoSpheres) (N : HolAutS2),
        π.a ((m u).1 : Fin d → ℝ) = u.1 → π.N ((m u).1 : Fin d → ℝ) = N → ‖u.1‖ < ntSpA1 C →
        IsContSection ncMU ξ → IsRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ξ (m u).2 →
        ∀ H : P1Bu1Base u.1 s η N ξ,
          (∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 →
            IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) (p1bu1NA H F)
              (D.A u w).1) ∧
          (∀ (ϖ : Form E2 sphere3) (w : (FS) 0), IsAntiOff jStd sphere3 ncMU ϖ →
            IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ϖ w.1 →
            repC (p1bu1NB H ϖ : Form E2 sphTree2.X) (D.B u w).1) ∧
          (∀ w, (p1bvΦ C).P u.1 0 (D.B u w) = D.B u w) ∧
          (∀ ζ, (p1bvΦ C).P u.1 0 ζ = ζ → D.B u (D.A u ζ) = ζ) ∧
          (∀ w, D.A u (D.B u w) = w) := by
  have haΛ : u₀.1 ∈ t4kΛ := hau ▸ H₀.ha
  -- the coefficients
  obtain ⟨g₁, g₂, k₁, k₂, ε, hε, hcoef⟩ := p1bv_exists_coefs (π := π) (s := s) hAs hc₀ hl₀ hsm
    H₀ hxc
  -- the families in `a`
  obtain ⟨B₁, hB₁o, hB₁a, -, Fa, Ra, hFa, hRa, hFR⟩ := p1bu1_exists_fibFam
    (J₀ := p1ncJ0) (c0 := (0 : E2)) (c0' := (0 : E2)) (ContinuousLinearMap.ext fun v => p1ncJ0_sq v)
    (p1nsCst E2 As) δs h0s hmonos (p1bvA0 C) C.δ C.h0 C.hmono s (p1bvA0_std C)
    (fun j => h1 j) (p1bvA0_glue C) haΛ
  obtain ⟨B₂, hB₂o, hB₂a, -, Th, hTh, hrTh⟩ := zq_exists_formFam (X := sphere3) rfl
    sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ (Nf := p1nsThf s) (N := p1nsTh s)
    (fun _ hκ y => contMDiffAt_p1nsThf s hκ y) (fun _ hκ y => p1nsTh_eq_f s hκ y)
    (p1nsCst E3 As) δs h0s hmonos haΛ
  obtain ⟨B₃, hB₃o, hB₃a, -, Ti, hTi, hrTi⟩ := zq_exists_formFam (X := sphere3) rfl
    sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ (Nf := p1nseThif s) (N := p1nseThi s)
    (fun _ hκ y => contMDiffAt_p1nseThif s hκ y) (fun _ hκ y => p1nseThi_eq_f s hκ y)
    (p1nsCst E3 As) δs h0s hmonos haΛ
  -- the operators which do not depend on `u`
  obtain ⟨In, hIn⟩ := p1bv_exists_in As δs h0s hmonos C
  obtain ⟨Dn, hDn⟩ := p1bv_exists_dn C
  obtain ⟨Up, hUp⟩ := p1bv_exists_up C
  obtain ⟨Ex, hEx⟩ := p1bv_exists_ext As δs h0s hmonos C
  have hFs : FormsDense jStd As δs h0s hmonos := ncM_formsDense δs h0s hmonos jStd As hAs
  obtain ⟨P, hP⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto contMDiff_ncMU jStd
    As hAs δs h0s hmonos hFs
  have hD0 : DiscsInCharts (p1nsCst E2 As) := fun _ _ _ => mem_extChartAt_source _
  have hFs0 : FormsDense p1bvJ0 (p1nsCst E2 As) δs h0s hmonos :=
    formsDense_of_discsInCharts rfl sphere3_chartsOnto contMDiff_const p1bvJ0 _ hD0 δs h0s hmonos
  obtain ⟨P₀, hP₀⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto contMDiff_const
    p1bvJ0 (p1nsCst E2 As) hD0 δs h0s hmonos hFs0
  let Rr : ℂ → ScOperator (fibreSc p1bvJ0 (p1nsCst E2 As) δs h0s hmonos hFs0)
      (fibreSc p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono (p1bv_cst_dense C)) :=
    famCodRestrict (p1bv_cst_dense C) fun a => (Ra a).comp (p1ncbIncl hFs0)
  have hRrm : ∀ a ∈ B₁, ∀ x : (fibreSc p1bvJ0 (p1nsCst E2 As) δs h0s hmonos hFs0) 0,
      ((Ra a).comp (p1ncbIncl hFs0)) 0 x ∈ fibreSpace p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono :=
    fun a ha x => (hFR a ha).2.2.2.1 x.1 x.2
  have hRr : ∀ n, IsScFam n ℂ _ _ B₁ Rr := fun n => by
    refine IsScFam.codRestrict (p1bv_cst_dense C) hB₁o hRrm ?_
    have h := (hRa n).sandwich (ScOperator.id _) (p1ncbIncl hFs0)
    exact h
  -- the neighbourhood
  have hmc : ContinuousOn m G := hm.isSc1.isSc0.continuousOn_base
  set G' : Set ((parDom ℂ W) 0) := G ∩ ((fun u => (u.1, m u)) ⁻¹'
    {q : ℂ × (p1buCX As d δs h0s hmonos) 0 | q.1 ∈ B₁ ∩ B₂ ∩ B₃ ∧
      ‖q.2.1 - (m u₀).1‖ < ε ∧ ‖q.2.2 - (m u₀).2‖ * (s2SupK As + 1) < ε}) with hG'
  have hG'o : IsOpen G' := by
    refine ContinuousOn.isOpen_inter_preimage (continuous_fst.continuousOn.prodMk hmc) hG ?_
    have o₁ : IsOpen {q : ℂ × (p1buCX As d δs h0s hmonos) 0 | q.1 ∈ B₁ ∩ B₂ ∩ B₃} :=
      ((hB₁o.inter hB₂o).inter hB₃o).preimage continuous_fst
    have o₂ : IsOpen {q : ℂ × (p1buCX As d δs h0s hmonos) 0 | ‖q.2.1 - (m u₀).1‖ < ε} :=
      isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).norm continuous_const
    have o₃ : IsOpen {q : ℂ × (p1buCX As d δs h0s hmonos) 0 |
        ‖q.2.2 - (m u₀).2‖ * (s2SupK As + 1) < ε} :=
      isOpen_lt ((((continuous_snd.comp continuous_snd).sub continuous_const).norm).mul
        continuous_const) continuous_const
    exact o₁.inter (o₂.inter o₃)
  have hu₀' : u₀ ∈ G' := by
    refine ⟨hu₀, ⟨⟨⟨hB₁a, hB₂a⟩, hB₃a⟩, ?_, ?_⟩⟩
    · rw [sub_self, norm_zero]; exact hε
    · rw [sub_self, norm_zero, zero_mul]; exact hε
  have hG'G : G' ⊆ G := inter_subset_left
  have hm' : IsScSmooth (E := parDom ℂ W) (F := p1buCX As d δs h0s hmonos) G' m :=
    hm.of_subset (relOpen_of_isOpen hG'o).isScDomain hG'G
  -- the two maps
  let A : (parDom ℂ W) 0 → (ntFib C) 0 →L[ℝ] (FS) 0 := fun u =>
    (P 0).comp (((p1buC_clm g₁ hAs GS δs h0s hmonos (m u)).comp ((Th u.1 0).comp (In 0))) +
      ((p1buC_clm g₂ hAs GS δs h0s hmonos (m u)).comp ((Fa u.1 0).comp (Dn 0))))
  let Bm : (parDom ℂ W) 0 → (FS) 0 →L[ℝ] (ntFib C) 0 := fun u =>
    ((Up 0).comp ((Rr u.1 0).comp ((P₀ 0).comp
        ((p1buC_clm (E' := E2) k₂ hAs GS δs h0s hmonos (m u)).comp (p1ncbIncl hFs 0))))) +
      ((Ex 0).comp ((Ti u.1 0).comp
        ((p1buC_clm (E' := E2) k₁ hAs GS δs h0s hmonos (m u)).comp (p1ncbIncl hFs 0))))
  have hA : P1BvFib G' A := by
    refine P1BvFib.comp hG'o (P1BvFib.op hG'o P) (P1BvFib.add hG'o ?_ ?_)
    · exact P1BvFib.comp hG'o (P1BvFib.coef g₁ hAs GS δs h0s hmonos hG'o hm')
        (P1BvFib.comp hG'o (P1BvFib.fam hG'o hB₂o hTh fun u hu => hu.2.1.1.2) (P1BvFib.op hG'o In))
    · exact P1BvFib.comp hG'o (P1BvFib.coef g₂ hAs GS δs h0s hmonos hG'o hm')
        (P1BvFib.comp hG'o (P1BvFib.fam hG'o hB₁o hFa fun u hu => hu.2.1.1.1) (P1BvFib.op hG'o Dn))
  have hB : P1BvFib G' Bm := by
    refine P1BvFib.add hG'o ?_ ?_
    · exact P1BvFib.comp hG'o (P1BvFib.op hG'o Up) (P1BvFib.comp hG'o
        (P1BvFib.fam hG'o hB₁o hRr fun u hu => hu.2.1.1.1) (P1BvFib.comp hG'o (P1BvFib.op hG'o P₀)
          (P1BvFib.comp hG'o (P1BvFib.coef (E' := E2) k₂ hAs GS δs h0s hmonos hG'o hm')
            (P1BvFib.op hG'o (p1ncbIncl hFs)))))
    · exact P1BvFib.comp hG'o (P1BvFib.op hG'o Ex) (P1BvFib.comp hG'o
        (P1BvFib.fam hG'o hB₃o hTi fun u hu => hu.2.1.2)
          (P1BvFib.comp hG'o (P1BvFib.coef (E' := E2) k₁ hAs GS δs h0s hmonos hG'o hm')
            (P1BvFib.op hG'o (p1ncbIncl hFs))))
  obtain ⟨D, hDA, hDB⟩ := p1bv_loc (Φ := p1bvΦ C) (F := FS) hA hB
  refine ⟨G', hG'o, hu₀', hG'G, D, fun u hu ξ η N ha hN hs hc hr H => ?_⟩
  rw [hDA, hDB]
  set l : Fin d → ℝ := (m u).1 with hl
  have H' : P1Bu1Base (π.a l) s η (π.N l) ξ := by rw [ha, hN]; exact H
  have hcf := hcoef l ξ η H' hu.2.2.1 fun i p hp => p1bv_near hc hc₀ hr hr₀ hu.2.2.2 i hp
  have huB₁ : u.1 ∈ B₁ := hu.2.1.1.1
  -- `A` represents `NA`
  have hKA : ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
      IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
      repC (F : Form E2 sphTree2.X) w.1 →
      IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) (p1bu1NA H' F) (A u w).1 := by
    intro F w hF hw
    have e1 := hrTh u.1 hu.2.1.1.2 _ _ (hIn F w hw)
    have e2 := (hFR u.1 huB₁).1 _ _ (p1bvQf_anti hF) (hDn F w hw)
    have f1 := p1bv_coef_rep_id (hA := hAs) (G := GS) hr l
      (fun i p hp => (hcf i p hp).1) e1
    have f2 := p1bv_coef_rep_id (E' := E2) (hA := hAs) (G := GS) hr l
      (fun i p hp => (hcf i p hp).2.1) e2
    have f3 := f1.add f2
    have e : (fun y : S2 => (p1bvL1 π s l η ξ y).comp (zqPull (X := sphere3) (p1nsTh s u.1)
        (p1bvIf F) y) : Form E2 sphere3) + (fun y : S2 => (p1bvL2 π s l η ξ y).comp
          (p1bu1Hat s u.1 (p1bvQf F) y) : Form E2 sphere3) = p1bu1NA H' F := by
      rw [p1bvNA_eq H' F, p1bvQf_eq, ha]
      rfl
    replace f3 := (congrArg (fun r => IsFormRep (A := As) (δ := δs) (h0 := h0s)
      (hmono := hmonos) r _) e).mp f3
    have hmem := formsSub_le jStd As δs h0s hmonos ⟨_, p1bvNA_anti H' hF, f3⟩
    have hp := congrArg Subtype.val (hP _ hmem)
    refine (congrArg (fun r => IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)
      (p1bu1NA H' F) r) hp).mpr f3
  -- `B` represents `NB`
  have hKB : ∀ (ϖ : Form E2 sphere3) (w : (FS) 0), IsAntiOff jStd sphere3 ncMU ϖ →
      IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ϖ w.1 →
      repC (p1bu1NB H' ϖ : Form E2 sphTree2.X) (Bm u w).1 := by
    intro ϖ w hϖ hw
    have e1 := p1bv_coef_rep_cst (E'' := E3) (hA := hAs) (G := GS) hr l
      (fun i p hp => (hcf i p hp).2.2.1) hw
    have e2 := p1bv_coef_rep_cst (E'' := E2) (hA := hAs) (G := GS) hr l
      (fun i p hp => (hcf i p hp).2.2.2) hw
    have hm2 := formsSub_le p1bvJ0 (p1nsCst E2 As) δs h0s hmonos ⟨_, p1bvK2_anti H' hϖ, e2⟩
    have f2 := (hFR u.1 huB₁).2.1 _ _ e2
    have f1 := hrTi u.1 hu.2.1.2 _ _ e1
    have f1' := hEx _ _ (by rw [← ha]; exact p1bvK1_anti H' hϖ) f1
    have hp := hP₀ _ hm2
    have hR : (Rr u.1 0 (P₀ 0 (p1buC_clm (E' := E2) k₂ hAs GS δs h0s hmonos (m u) w.1))).1 =
        Ra u.1 0 (p1buC_clm (E' := E2) k₂ hAs GS δs h0s hmonos (m u) w.1) := by
      have h := famCodRestrict_apply (p1bv_cst_dense C)
        (T := fun a : ℂ => (Ra a).comp (p1ncbIncl hFs0)) (a := u.1) (hRrm u.1 huB₁) 0
        (P₀ 0 (p1buC_clm (E' := E2) k₂ hAs GS δs h0s hmonos (m u) w.1))
      exact h.trans (congrArg (Ra u.1 0) (congrArg Subtype.val hp))
    have f2' := hUp _ (Rr u.1 0 (P₀ 0 (p1buC_clm (E' := E2) k₂ hAs GS δs h0s hmonos (m u) w.1)))
      (hR ▸ f2)
    have f3 := f2'.add f1'
    rw [p1bvNB_eq' H' ϖ]
    rw [ha]
    exact f3
  have hform : ∀ w : (FS) 0, ∃ ϖ, IsAntiOff jStd sphere3 ncMU ϖ ∧
      IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ϖ w.1 := fun w =>
    p1bz9_ex_form w.2
  have huΛ : u.1 ∈ t4kΛ := H.ha
  -- `ρ_a` on representatives
  have hrho : ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
      repC (F : Form E2 sphTree2.X) w.1 →
      repC (p1bu1NB H' (p1bu1NA H' F) : Form E2 sphTree2.X) ((p1bvΦ C).P u.1 0 w).1 := by
    intro F w hw
    have h := p1bz11_BH_rep huΛ η H.hU C h1 hs hw
    have e : (p1bu1NB H' (p1bu1NA H' F) : Form E2 twoSpheres) =
        (p1bu1TrN huΛ η H.hU).B ((p1bu1TrN huΛ η H.hU).H F) := by
      rw [p1bu1_NBA, P1Bu1Tr.BH _ huΛ, p1bvQf_eq, p1bvQf_eq, p1bvUf_eq, p1bvUf_eq, ha]
    rw [e]
    exact h
  refine ⟨fun F w hF hw => ?_, fun ϖ w hϖ hw => ?_, fun w => ?_, fun ζ hζ => ?_, fun w => ?_⟩
  · have h := hKA F w hF hw
    have e : p1bu1NA H' F = p1bu1NA H F := by
      subst hN
      exact p1bvNA_cast ha H' H F
    rw [e] at h
    exact h
  · have h := hKB ϖ w hϖ hw
    have e : p1bu1NB H' ϖ = p1bu1NB H ϖ := by
      subst hN
      exact p1bvNB_cast ha H' H ϖ
    rw [e] at h
    exact h
  · obtain ⟨ϖ, hϖ, hw⟩ := hform w
    have h2 := hKB ϖ w hϖ hw
    have h3 := hrho _ _ h2
    rw [p1bu1_NAB] at h3
    exact Subtype.ext (h3.unique h2)
  · obtain ⟨F, hF, hr'⟩ := p1bz9_ex_form ζ.2
    have h2 := hKB _ _ (p1bvNA_anti H' hF) (hKA F ζ hF hr')
    have h3 := hrho F ζ hr'
    exact (Subtype.ext (h2.unique h3)).trans hζ
  · obtain ⟨ϖ, hϖ, hw⟩ := hform w
    have h2 := hKA _ _ (p1bvNB_anti H' hϖ) (hKB ϖ w hϖ hw)
    rw [p1bu1_NAB] at h2
    exact Subtype.ext (h2.unique hw)

end Loc

end GWMemoir
