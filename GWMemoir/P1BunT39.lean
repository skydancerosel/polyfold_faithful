import GWMemoir.P1BunT38

/-!
# The fibre map near a point for a general normalization, as ambient maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Lemma 3.17 (pp. 72–74) and §4 (pp. 101–121): the statements of `GWMemoir.P1BunT34` for
the fibre maps `NA`, `NB` of `GWMemoir.P1BunT37` along a family of normalizations `Θ_v`, `v` in the
parameter space `V` of a chart over `S² ∪ S²`.

* **`p1bvtNA_anti`**, **`p1bvtNB_anti`**: `NA` and `NB` preserve anti-linearity;
* `P1BvtOps`: the families of the hat gluing, the splitting and the pull-backs by `Θ_v`, `Θ_v⁻¹`
  near a point of `V`;
* **`p1bvt_local`**: near `u₀` there are `A`, `B`, sc-smooth in all variables with their
  `[1]`-parts, with: `A` represents `NA`, `B` represents `NB`, `ρ_a B = B`, `B A = 1` on
  `{ρ_a ζ = ζ}`, `A B = 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory TopologicalSpace
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Complex linearity and anti-linear forms -/

section Anti

variable {d : ℕ} {π : P1BvtPar d} {l : Fin d → ℝ} {η : Section E2 twoSpheres}
  {ξ : Section E2 sphere3} (H : P1BvtBase (π.a l) (π.Θ l) η (π.N l) ξ)

include H

/-- `L(y)⁻¹` is complex linear. -/
lemma p1bvtNLi_J (y : S2) (v : E2) : p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y (jStd.J y v) =
    jStd.J (p1bvtw π l η y) (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y v) := by
  set L := p1bvtNL (π.a l) (π.Θ l) η (π.N l) ξ y
  set Li := p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y
  have h1 : ∀ w, L (Li w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (p1bvtNL_Li H y)
  have h2 : ∀ w, Li (L w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (p1bvtNLi_L H y)
  have h3 : L (jStd.J (p1bvtw π l η y) (Li v)) = jStd.J y (L (Li v)) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T (Li v)) (p1bvtNL_J H y)
  rw [h1] at h3
  rw [← h3, h2]

/-- Where `χ ≠ 0` the glued map takes values in the chart at `e₂`. -/
lemma p1bvt_w_src {y : S2} (h : p1bu1Chi (p1bvtz π l y) ≠ 0) :
    p1bvtw π l η y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
  p1bu1G_source η (by linarith [p1bu1Chi_ht h])

/-- `L₂ J₀ = j L₂`. -/
lemma p1bvtL2_J (y : S2) (v : E2) :
    p1bvtL2 π l η ξ y (p1ncJ0 v) = jStd.J y (p1bvtL2 π l η ξ y v) := by
  change p1bu1Chi (p1bvtz π l y) • p1bvtNL (π.a l) (π.Θ l) η (π.N l) ξ y
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bvtw π l η y) (p1bvtw π l η y) (p1ncJ0 v)) =
    jStd.J y (p1bu1Chi (p1bvtz π l y) • p1bvtNL (π.a l) (π.Θ l) η (π.N l) ξ y
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bvtw π l η y) (p1bvtw π l η y) v))
  by_cases h : p1bu1Chi (p1bvtz π l y) = 0
  · rw [h, zero_smul, zero_smul, map_zero]
  · have e1 := congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bu1_tcc_J (p1bvt_w_src H h))
    have e2 := congrArg (fun T : E2 →L[ℝ] E2 => T (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
      (p1bvtw π l η y) (p1bvtw π l η y) v)) (p1bvtNL_J H y)
    simp only [ContinuousLinearMap.comp_apply] at e1 e2
    rw [map_smul, e1]
    exact congrArg _ e2

/-- `K₂ j = J₀ K₂`. -/
lemma p1bvtK2_J (y : S2) (v : E2) :
    p1bvtK2 π l η ξ y (jStd.J y v) = p1ncJ0 (p1bvtK2 π l η ξ y v) := by
  change (1 - (1 - p1bu1Chi (p1bvtz π l y) ^ 2) ^ 2) •
      tangentCoordChange 𝓘(ℝ, E2) (p1bvtw π l η y) (pt 2 : S2) (p1bvtw π l η y)
        (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y (jStd.J y v)) =
    p1ncJ0 ((1 - (1 - p1bu1Chi (p1bvtz π l y) ^ 2) ^ 2) •
      tangentCoordChange 𝓘(ℝ, E2) (p1bvtw π l η y) (pt 2 : S2) (p1bvtw π l η y)
        (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y v))
  by_cases h : p1bu1Chi (p1bvtz π l y) = 0
  · rw [h]; norm_num
  · rw [map_smul, p1bvtNLi_J H]
    exact congrArg _ (p1nc_tcc_j (p1bvt_w_src H h) _)

/-- `M⁻¹ j = j M⁻¹` where `χ ≠ 1`. -/
lemma p1bvtMi_J {z : S2} (h : p1bu1Chi z ≠ 1) (v : E2) :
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
lemma p1bvtM_J {z : S2} (h : p1bu1Chi z ≠ 1) (v : E2) :
    p1bu1M η z (jStd.J z v) = jStd.J (p1bu1G (π.a l) η z) (p1bu1M η z v) := by
  have hG : p1bu1G (π.a l) η z = p1NLoc.ex ⟨z, η (Sum.inl z)⟩ :=
    p1bu1_gl_far isCutoff_stdCutoff H.ha _ (p1bu1Chi_ht' h).le
  rw [hG]
  exact congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1NLoc.transport_comp_J jStd z (η (Sum.inl z)))

/-- **`NA F` is anti-linear** along the identity for `F` anti-linear along `(id, e₂)`. -/
theorem p1bvtNA_anti {F : Form E2 twoSpheres}
    (hF : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X)) :
    IsAntiOff jStd sphere3 ncMU (p1bvtNA H F) := by
  rw [p1bvtNA_eq H F, p1bvQf_eq]
  refine IsAntiOff.add (X := sphere3) (u := ncMU) jStd (fun y _ => ?_) fun y hy => ?_
  · change S2 at y
    set z := p1bvtz π l y with hz
    set v' : E2 → E2 := fun v => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (π.Θ l) y v with hv'
    have hval : ∀ v : E2, p1bvMl (p1bvtL1 π l η ξ) (zwPull (π.Θ l)
        (p1bvMl incD (zwM (fun z => 1 - p1bu1Chi z) (zwSide Sum.inl F)))) y v =
        (1 - p1bu1Chi z ^ 2) • p1bvtNL (π.a l) (π.Θ l) η (π.N l) ξ y
          (p1bu1M η z (F (Sum.inl z) (v' v))) := fun v => by
      rw [← p1bvtL1_incD H y (F (Sum.inl z) (v' v))]
      change p1bvtL1 π l η ξ y (incD z ((1 - p1bu1Chi z) • F (Sum.inl z) (v' v))) = _
      rw [map_smul, map_smul]
    have hj : ∀ v : E2, v' (jStdMap y v) = jStdMap z (v' v) := fun v =>
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (H.hol y)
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
        (p1bvtNL_J H y)
      simp only [ContinuousLinearMap.comp_apply] at e3
      rw [map_smul, hj, ← neg_eq_iff_eq_neg.2 ha, map_neg, map_neg, smul_neg, neg_neg,
        p1bvtM_J H h]
      exact congrArg _ e3.symm
  · have h := p1bvtHat_anti H.ha H.hol (p1bvQf_anti hF) y hy
    rw [NodalSurface.mem_antiLinearForms] at h ⊢
    intro v
    have h' : p1ncJ0 (p1bvtHat (π.a l) (π.Θ l) (p1bvQf F) y v) =
        -(p1bvtHat (π.a l) (π.Θ l) (p1bvQf F) y (sphere3.j.J y v)) := h v
    change jStd.J y (p1bvtL2 π l η ξ y (p1bvtHat (π.a l) (π.Θ l) (p1bvQf F) y v)) =
      -(p1bvtL2 π l η ξ y (p1bvtHat (π.a l) (π.Θ l) (p1bvQf F) y (sphere3.j.J y v)))
    exact ((p1bvtL2_J H y _).symm.trans (congrArg (p1bvtL2 π l η ξ y) h')).trans (map_neg _ _)

/-- `K₂ ϖ` is anti-linear for `J₀`. -/
lemma p1bvtK2_anti {ϖ : Form E2 sphere3} (h : IsAntiOff jStd sphere3 ncMU ϖ) :
    IsAntiOff p1bvJ0 sphere3 (fun _ => (0 : E2)) (p1bvMl (p1bvtK2 π l η ξ) ϖ) := by
  intro y hy
  have h1 := h y hy
  rw [NodalSurface.mem_antiLinearForms] at h1 ⊢
  intro v
  have h' : jStd.J y (ϖ y v) = -(ϖ y (sphere3.j.J y v)) := h1 v
  change p1ncJ0 (p1bvtK2 π l η ξ y (ϖ y v)) = -(p1bvtK2 π l η ξ y (ϖ y (sphere3.j.J y v)))
  exact ((p1bvtK2_J H y (ϖ y v)).symm.trans (congrArg (p1bvtK2 π l η ξ y) h')).trans (map_neg _ _)

/-- `T retr (Θ_a⁻¹)^*(K₁ ϖ)` is anti-linear along the identity. -/
lemma p1bvtK1_anti {ϖ : Form E2 sphere3} (h : IsAntiOff jStd sphere3 ncMU ϖ) :
    IsAntiOff jStd sphere3 ncMU (p1bvMl retrD (zwPull (π.Θ l).symm
      (p1bvMl (p1bvtK1 π l η ξ) ϖ))) := by
  intro z hz
  change S2 at z
  set y : S2 := (π.Θ l).symm z with hy
  have hzy : p1bvtz π l y = z := (π.Θ l).apply_symm_apply z
  set v' : E2 → E2 := fun v => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (π.Θ l).symm z v
  have hval : ∀ v : E2, p1bvMl retrD (zwPull (π.Θ l).symm
      (p1bvMl (p1bvtK1 π l η ξ) ϖ)) z v = (1 - p1bu1Chi z ^ 2) •
        Ring.inverse (p1bu1M η z) (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y (ϖ y (v' v))) :=
      fun v => by
    change retrD z ((1 - p1bu1Chi (p1bvtz π l y) ^ 2) • incD (p1bvtz π l y)
      (Ring.inverse (p1bu1M η (p1bvtz π l y)) (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y
        (ϖ y (v' v))))) = _
    rw [hzy, map_smul, retrD_incD]
  have hj : ∀ v : E2, v' (jStdMap z v) = jStdMap y (v' v) := fun v =>
    congrArg (fun T : E2 →L[ℝ] E2 => T v)
      (zr_holo_symm (X := sphere3) (N := π.Θ l) H.hol z)
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  change jStd.J z (_ : E2) = -(_ : E2)
  refine (congrArg (jStd.J z) (hval v)).trans (Eq.trans ?_
    (congrArg (fun r : E2 => -r) (hval (jStdMap z v))).symm)
  by_cases hχ : p1bu1Chi z = 1
  · rw [hχ]; simp
  · have ha : jStd.J y (ϖ y (v' v)) = -(ϖ y (jStdMap y (v' v))) :=
      congrArg (fun T : E2 →L[ℝ] E2 => T (v' v)) (h y fun q hq => absurd hq (notMem_empty q))
    rw [map_smul, hj, ← neg_eq_iff_eq_neg.2 ha, map_neg, map_neg, smul_neg, neg_neg,
      p1bvtNLi_J H]
    have e : p1bvtw π l η y = p1bu1G (π.a l) η z := congrArg (p1bu1G (π.a l) η) hzy
    rw [e]
    exact congrArg _ (p1bvtMi_J H hχ _).symm

/-- `NB ϖ = U Spl(K₂ ϖ) + ((1 - χ²) T retr (Θ_a⁻¹)^*(K₁ ϖ), 0)`. -/
lemma p1bvtNB_eq' (ϖ : Form E2 sphere3) :
    p1bvtNB H ϖ = p1bvUf (p1bvtSpl (π.a l) (π.Θ l) (p1bvMl (p1bvtK2 π l η ξ) ϖ)) +
      p1bvEf (zwPull (π.Θ l).symm (p1bvMl (p1bvtK1 π l η ξ) ϖ)) := by
  rw [p1bvtNB_eq H ϖ, p1bvUf_eq]
  rfl

/-- **`NB ϖ` is anti-linear** along `(id, e₂)` for `ϖ` anti-linear along the identity. -/
theorem p1bvtNB_anti {ϖ : Form E2 sphere3} (h : IsAntiOff jStd sphere3 ncMU ϖ) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (p1bvtNB H ϖ : Form E2 sphTree2.X) := by
  rw [p1bvtNB_eq' H ϖ]
  exact IsAntiOff.add (X := sphTree2.X) (u := ntCentre2.fold) jStd
    (p1bvUf_anti (p1bvtSpl_anti H.hol (p1bvtK2_anti H h)))
    (p1bvEf_anti (p1bvtK1_anti H h))

end Anti

/-! ## 2. The operators near a point -/

section Loc

/-- `NA` does not depend on the name of `a`. -/
lemma p1bvtNA_cast {a a' : ℂ} (h : a = a') {Θ Θ' : S2D} (h' : Θ = Θ')
    {η : Section E2 twoSpheres} {N : HolAutS2}
    {ξ : Section E2 sphere3} (H : P1BvtBase a Θ η N ξ) (H' : P1BvtBase a' Θ' η N ξ)
    (F : Form E2 twoSpheres) : p1bvtNA H F = p1bvtNA H' F := by
  subst h; subst h'; rfl

/-- `NB` does not depend on the name of `a`. -/
lemma p1bvtNB_cast {a a' : ℂ} (h : a = a') {Θ Θ' : S2D} (h' : Θ = Θ')
    {η : Section E2 twoSpheres} {N : HolAutS2}
    {ξ : Section E2 sphere3} (H : P1BvtBase a Θ η N ξ) (H' : P1BvtBase a' Θ' η N ξ)
    (ϖ : Form E2 sphere3) : p1bvtNB H ϖ = p1bvtNB H' ϖ := by
  subst h; subst h'; rfl

variable (C : NTChart sphTree2 ntCentre2)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach} {d : ℕ}
  (π : P1BvtPar d)

local notation "FS" => s2FibSc jStd hAs δs h0s hmonos
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **The families of the hat gluing, the splitting and the pull-backs** by `Θ_v`, `Θ_v⁻¹` near a
point `v₀` of the parameter space `V` of the chart, in the class `IsScFam n` for every `n`. -/
structure P1BvtOps (a : V → ℂ) (Θ : V → S2D) (v₀ : V) where
  B : Set V
  open_B : IsOpen B
  mem : v₀ ∈ B
  Fa : V → ScOperator (fibreBlocks (p1bvA0 C) C.δ C.h0 C.hmono)
    (fibreBlocks (p1nsCst E2 As) δs h0s hmonos)
  Ra : V → ScOperator (fibreBlocks (p1nsCst E2 As) δs h0s hmonos)
    (fibreBlocks (p1bvA0 C) C.δ C.h0 C.hmono)
  Th : V → ScOperator (fibreBlocks (p1nsCst E3 As) δs h0s hmonos)
    (fibreBlocks (p1nsCst E3 As) δs h0s hmonos)
  Ti : V → ScOperator (fibreBlocks (p1nsCst E3 As) δs h0s hmonos)
    (fibreBlocks (p1nsCst E3 As) δs h0s hmonos)
  hFa : ∀ n, IsScFam n V _ _ B Fa
  hRa : ∀ n, IsScFam n V _ _ B Ra
  hTh : ∀ n, IsScFam n V _ _ B Th
  hTi : ∀ n, IsScFam n V _ _ B Ti
  rFa : ∀ v ∈ B, ∀ (ν : Form E2 twoSpheres) (x : (fibreBlocks (p1bvA0 C) C.δ C.h0 C.hmono) 0),
    IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν → IsFormRep (A := p1bvA0 C) ν x →
      IsFormRep (A := p1nsCst E2 As) (p1bvtHat (a v) (Θ v) ν) (Fa v 0 x)
  rRa : ∀ v ∈ B, ∀ (φ : Form E2 sphere3) (x : (fibreBlocks (p1nsCst E2 As) δs h0s hmonos) 0),
    IsFormRep (A := p1nsCst E2 As) φ x →
      IsFormRep (A := p1bvA0 C) (p1bvtSpl (a v) (Θ v) φ) (Ra v 0 x)
  mRa : ∀ v ∈ B, ∀ x ∈ fibreSpace p1bvJ0 (p1nsCst E2 As) δs h0s hmonos,
    Ra v 0 x ∈ fibreSpace p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono
  rTh : ∀ v ∈ B, ∀ (ξ : Form E3 sphere3) (x : (fibreBlocks (p1nsCst E3 As) δs h0s hmonos) 0),
    IsFormRep (A := p1nsCst E3 As) ξ x →
      IsFormRep (A := p1nsCst E3 As) (zwPull (Θ v) ξ) (Th v 0 x)
  rTi : ∀ v ∈ B, ∀ (ξ : Form E3 sphere3) (x : (fibreBlocks (p1nsCst E3 As) δs h0s hmonos) 0),
    IsFormRep (A := p1nsCst E3 As) ξ x →
      IsFormRep (A := p1nsCst E3 As) (zwPull (Θ v).symm ξ) (Ti v 0 x)

/-- **The fibre map near a point is given by ambient maps**, sc-smooth in all variables on `[0]`
and on `[1]`: at every parameter `u` near `u₀` with base data `(a, Θ, η, N, ξ)`, `ξ` represented
by `(m u).2` and `(a, Θ, N)` the values of `π` at `(m u).1`, the map `A(u)` represents `NA`,
`B(u)` represents `NB`, `ρ_a B(u) = B(u)`,
`B(u) A(u) = 1` on `{ρ_a ζ = ζ}` and `A(u) B(u) = 1`. -/
theorem p1bvt_local (GS : GlueData As) (h1 : ∀ o, C.A.s0 o = 1) {u₀ : (parDom V W) 0}
    {G : Set ((parDom V W) 0)}
    (hG : IsOpen G) (hu₀ : u₀ ∈ G) {m : (parDom V W) 0 → (p1buCX As d δs h0s hmonos) 0}
    (hm : IsScSmooth (E := parDom V W) (F := p1buCX As d δs h0s hmonos) G m)
    {ξ₀ : Section E2 sphere3} {η₀ : Section E2 twoSpheres} (hc₀ : IsContSection ncMU ξ₀)
    (hr₀ : IsRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ξ₀ (m u₀).2)
    (hl₀ : (m u₀).1 ≠ 0)
    (hsm : ∀ᶠ l : Fin d → ℝ in 𝓝 ((m u₀).1 : Fin d → ℝ), π.SmAt l)
    {α : V → ℂ} {Θ : V → S2D} (O : P1BvtOps C (As := As) δs h0s hmonos α Θ u₀.1)
    (H₀ : P1BvtBase (π.a ((m u₀).1 : Fin d → ℝ)) (π.Θ ((m u₀).1 : Fin d → ℝ)) η₀
      (π.N ((m u₀).1 : Fin d → ℝ)) ξ₀)
    (hxc : ∀ i, ∀ p ∈ closedDisc, (p1bvPl (As.center i) (As.ε i) p, p1bvRd As ξ₀ i p) ∈
      s2Good jStd (As.center i)) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧
      ∃ (A : (parDom V W) 0 → (ntFib C) 0 →L[ℝ] (FS) 0)
        (Bm : (parDom V W) 0 → (FS) 0 →L[ℝ] (ntFib C) 0), P1BvFib G' A ∧ P1BvFib G' Bm ∧
      ∀ u ∈ G', ∀ (ξ : Section E2 sphere3) (η : Section E2 twoSpheres) (N : HolAutS2),
        π.a ((m u).1 : Fin d → ℝ) = α u.1 → π.Θ ((m u).1 : Fin d → ℝ) = Θ u.1 →
        π.N ((m u).1 : Fin d → ℝ) = N → ‖α u.1‖ < ntSpA1 C →
        IsContSection ncMU ξ → IsRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ξ (m u).2 →
        ∀ H : P1BvtBase (α u.1) (Θ u.1) η N ξ,
          (∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 →
            IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) (p1bvtNA H F)
              (A u w).1) ∧
          (∀ (ϖ : Form E2 sphere3) (w : (FS) 0), IsAntiOff jStd sphere3 ncMU ϖ →
            IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ϖ w.1 →
            repC (p1bvtNB H ϖ : Form E2 sphTree2.X) (Bm u w).1) ∧
          (∀ w, p1b3Rho C (fun _ => α u.1) 0 (Bm u w) = Bm u w) ∧
          (∀ ζ, p1b3Rho C (fun _ => α u.1) 0 ζ = ζ → Bm u (A u ζ) = ζ) ∧
          (∀ w, A u (Bm u w) = w) := by
  -- the coefficients
  obtain ⟨g₁, g₂, k₁, k₂, ε, hε, hcoef⟩ := p1bvt_exists_coefs (π := π) hAs hc₀ hl₀ hsm
    H₀ hxc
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
  let Rr : V → ScOperator (fibreSc p1bvJ0 (p1nsCst E2 As) δs h0s hmonos hFs0)
      (fibreSc p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono (p1bv_cst_dense C)) :=
    famCodRestrict (p1bv_cst_dense C) fun a => (O.Ra a).comp (p1ncbIncl hFs0)
  have hRrm : ∀ a ∈ O.B, ∀ x : (fibreSc p1bvJ0 (p1nsCst E2 As) δs h0s hmonos hFs0) 0,
      ((O.Ra a).comp (p1ncbIncl hFs0)) 0 x ∈ fibreSpace p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono :=
    fun a ha x => O.mRa a ha x.1 x.2
  have hRr : ∀ n, IsScFam n V _ _ O.B Rr := fun n => by
    refine IsScFam.codRestrict (p1bv_cst_dense C) O.open_B hRrm ?_
    have h := (O.hRa n).sandwich (ScOperator.id _) (p1ncbIncl hFs0)
    exact h
  -- the neighbourhood
  have hmc : ContinuousOn m G := hm.isSc1.isSc0.continuousOn_base
  set G' : Set ((parDom V W) 0) := G ∩ ((fun u => (u.1, m u)) ⁻¹'
    {q : V × (p1buCX As d δs h0s hmonos) 0 | q.1 ∈ O.B ∧
      ‖q.2.1 - (m u₀).1‖ < ε ∧ ‖q.2.2 - (m u₀).2‖ * (s2SupK As + 1) < ε}) with hG'
  have hG'o : IsOpen G' := by
    refine ContinuousOn.isOpen_inter_preimage (continuous_fst.continuousOn.prodMk hmc) hG ?_
    have o₁ : IsOpen {q : V × (p1buCX As d δs h0s hmonos) 0 | q.1 ∈ O.B} :=
      O.open_B.preimage continuous_fst
    have o₂ : IsOpen {q : V × (p1buCX As d δs h0s hmonos) 0 | ‖q.2.1 - (m u₀).1‖ < ε} :=
      isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).norm continuous_const
    have o₃ : IsOpen {q : V × (p1buCX As d δs h0s hmonos) 0 |
        ‖q.2.2 - (m u₀).2‖ * (s2SupK As + 1) < ε} :=
      isOpen_lt ((((continuous_snd.comp continuous_snd).sub continuous_const).norm).mul
        continuous_const) continuous_const
    exact o₁.inter (o₂.inter o₃)
  have hu₀' : u₀ ∈ G' := by
    refine ⟨hu₀, ⟨O.mem, ?_, ?_⟩⟩
    · rw [sub_self, norm_zero]; exact hε
    · rw [sub_self, norm_zero, zero_mul]; exact hε
  have hG'G : G' ⊆ G := inter_subset_left
  have hm' : IsScSmooth (E := parDom V W) (F := p1buCX As d δs h0s hmonos) G' m :=
    hm.of_subset (relOpen_of_isOpen hG'o).isScDomain hG'G
  -- the two maps
  let A : (parDom V W) 0 → (ntFib C) 0 →L[ℝ] (FS) 0 := fun u =>
    (P 0).comp (((p1buC_clm g₁ hAs GS δs h0s hmonos (m u)).comp ((O.Th u.1 0).comp (In 0))) +
      ((p1buC_clm g₂ hAs GS δs h0s hmonos (m u)).comp ((O.Fa u.1 0).comp (Dn 0))))
  let Bm : (parDom V W) 0 → (FS) 0 →L[ℝ] (ntFib C) 0 := fun u =>
    ((Up 0).comp ((Rr u.1 0).comp ((P₀ 0).comp
        ((p1buC_clm (E' := E2) k₂ hAs GS δs h0s hmonos (m u)).comp (p1ncbIncl hFs 0))))) +
      ((Ex 0).comp ((O.Ti u.1 0).comp
        ((p1buC_clm (E' := E2) k₁ hAs GS δs h0s hmonos (m u)).comp (p1ncbIncl hFs 0))))
  have hA : P1BvFib G' A := by
    refine P1BvFib.comp hG'o (P1BvFib.op hG'o P) (P1BvFib.add hG'o ?_ ?_)
    · exact P1BvFib.comp hG'o (P1BvFib.coef g₁ hAs GS δs h0s hmonos hG'o hm')
        (P1BvFib.comp hG'o (P1BvFib.fam hG'o O.open_B O.hTh fun u hu => hu.2.1)
          (P1BvFib.op hG'o In))
    · exact P1BvFib.comp hG'o (P1BvFib.coef g₂ hAs GS δs h0s hmonos hG'o hm')
        (P1BvFib.comp hG'o (P1BvFib.fam hG'o O.open_B O.hFa fun u hu => hu.2.1)
          (P1BvFib.op hG'o Dn))
  have hB : P1BvFib G' Bm := by
    refine P1BvFib.add hG'o ?_ ?_
    · exact P1BvFib.comp hG'o (P1BvFib.op hG'o Up) (P1BvFib.comp hG'o
        (P1BvFib.fam hG'o O.open_B hRr fun u hu => hu.2.1) (P1BvFib.comp hG'o (P1BvFib.op hG'o P₀)
          (P1BvFib.comp hG'o (P1BvFib.coef (E' := E2) k₂ hAs GS δs h0s hmonos hG'o hm')
            (P1BvFib.op hG'o (p1ncbIncl hFs)))))
    · exact P1BvFib.comp hG'o (P1BvFib.op hG'o Ex) (P1BvFib.comp hG'o
        (P1BvFib.fam hG'o O.open_B O.hTi fun u hu => hu.2.1)
          (P1BvFib.comp hG'o (P1BvFib.coef (E' := E2) k₁ hAs GS δs h0s hmonos hG'o hm')
            (P1BvFib.op hG'o (p1ncbIncl hFs))))
  refine ⟨G', hG'o, hu₀', hG'G, A, Bm, hA, hB, fun u hu ξ η N ha hΘ hN hs hc hr H => ?_⟩
  set l : Fin d → ℝ := (m u).1 with hl
  have H' : P1BvtBase (π.a l) (π.Θ l) η (π.N l) ξ := by rw [ha, hΘ, hN]; exact H
  have hcf := hcoef l ξ η H' hu.2.2.1 fun i p hp => p1bv_near hc hc₀ hr hr₀ hu.2.2.2 i hp
  have huB : u.1 ∈ O.B := hu.2.1
  -- `A` represents `NA`
  have hKA : ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
      IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
      repC (F : Form E2 sphTree2.X) w.1 →
      IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) (p1bvtNA H' F) (A u w).1 := by
    intro F w hF hw
    have e1 := O.rTh u.1 huB _ _ (hIn F w hw)
    have e2 := O.rFa u.1 huB _ _ (p1bvQf_anti hF) (hDn F w hw)
    have f1 := p1bv_coef_rep_id (hA := hAs) (G := GS) hr l
      (fun i p hp => (hcf i p hp).1) e1
    have f2 := p1bv_coef_rep_id (E' := E2) (hA := hAs) (G := GS) hr l
      (fun i p hp => (hcf i p hp).2.1) e2
    have f3 := f1.add f2
    have e : (fun y : S2 => (p1bvtL1 π l η ξ y).comp (zwPull (Θ u.1)
        (p1bvIf F) y) : Form E2 sphere3) + (fun y : S2 => (p1bvtL2 π l η ξ y).comp
          (p1bvtHat (α u.1) (Θ u.1) (p1bvQf F) y) : Form E2 sphere3) = p1bvtNA H' F := by
      rw [p1bvtNA_eq H' F, p1bvQf_eq, ha, hΘ]
      rfl
    replace f3 := (congrArg (fun r => IsFormRep (A := As) (δ := δs) (h0 := h0s)
      (hmono := hmonos) r _) e).mp f3
    have hmem := formsSub_le jStd As δs h0s hmonos ⟨_, p1bvtNA_anti H' hF, f3⟩
    have hp := congrArg Subtype.val (hP _ hmem)
    refine (congrArg (fun r => IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)
      (p1bvtNA H' F) r) hp).mpr f3
  -- `B` represents `NB`
  have hKB : ∀ (ϖ : Form E2 sphere3) (w : (FS) 0), IsAntiOff jStd sphere3 ncMU ϖ →
      IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ϖ w.1 →
      repC (p1bvtNB H' ϖ : Form E2 sphTree2.X) (Bm u w).1 := by
    intro ϖ w hϖ hw
    have e1 := p1bv_coef_rep_cst (E'' := E3) (hA := hAs) (G := GS) hr l
      (fun i p hp => (hcf i p hp).2.2.1) hw
    have e2 := p1bv_coef_rep_cst (E'' := E2) (hA := hAs) (G := GS) hr l
      (fun i p hp => (hcf i p hp).2.2.2) hw
    have hm2 := formsSub_le p1bvJ0 (p1nsCst E2 As) δs h0s hmonos ⟨_, p1bvtK2_anti H' hϖ, e2⟩
    have f2 := O.rRa u.1 huB _ _ e2
    have f1 := O.rTi u.1 huB _ _ e1
    have f1' := hEx _ _ (by rw [← hΘ]; exact p1bvtK1_anti H' hϖ) f1
    have hp := hP₀ _ hm2
    have hR : (Rr u.1 0 (P₀ 0 (p1buC_clm (E' := E2) k₂ hAs GS δs h0s hmonos (m u) w.1))).1 =
        O.Ra u.1 0 (p1buC_clm (E' := E2) k₂ hAs GS δs h0s hmonos (m u) w.1) := by
      have h := famCodRestrict_apply (p1bv_cst_dense C)
        (T := fun a : V => (O.Ra a).comp (p1ncbIncl hFs0)) (a := u.1) (hRrm u.1 huB) 0
        (P₀ 0 (p1buC_clm (E' := E2) k₂ hAs GS δs h0s hmonos (m u) w.1))
      exact h.trans (congrArg (O.Ra u.1 0) (congrArg Subtype.val hp))
    have f2' := hUp _ (Rr u.1 0 (P₀ 0 (p1buC_clm (E' := E2) k₂ hAs GS δs h0s hmonos (m u) w.1)))
      (hR ▸ f2)
    have f3 := f2'.add f1'
    rw [p1bvtNB_eq' H' ϖ]
    rw [ha, hΘ]
    exact f3
  have hform : ∀ w : (FS) 0, ∃ ϖ, IsAntiOff jStd sphere3 ncMU ϖ ∧
      IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ϖ w.1 := fun w =>
    p1bz9_ex_form w.2
  have huΛ : α u.1 ∈ t4kΛ := H.ha
  -- `ρ_a` on representatives
  have hrho : ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
      repC (F : Form E2 sphTree2.X) w.1 →
      repC (p1bvtNB H' (p1bvtNA H' F) : Form E2 sphTree2.X) (p1b3Rho C (fun _ => α u.1) 0 w).1 := by
    intro F w hw
    have h := p1bz11_BH_rep huΛ η H.hU C h1 hs hw
    have e : (p1bvtNB H' (p1bvtNA H' F) : Form E2 twoSpheres) =
        (p1bu1TrN huΛ η H.hU).B ((p1bu1TrN huΛ η H.hU).H F) := by
      rw [p1bvt_NBA, P1Bu1Tr.BH _ huΛ, p1bvQf_eq, p1bvQf_eq, p1bvUf_eq, p1bvUf_eq, ha]
    rw [e]
    exact h
  refine ⟨fun F w hF hw => ?_, fun ϖ w hϖ hw => ?_, fun w => ?_, fun ζ hζ => ?_, fun w => ?_⟩
  · have h := hKA F w hF hw
    have e : p1bvtNA H' F = p1bvtNA H F := by
      subst hN
      exact p1bvtNA_cast ha hΘ H' H F
    rw [e] at h
    exact h
  · have h := hKB ϖ w hϖ hw
    have e : p1bvtNB H' ϖ = p1bvtNB H ϖ := by
      subst hN
      exact p1bvtNB_cast ha hΘ H' H ϖ
    rw [e] at h
    exact h
  · obtain ⟨ϖ, hϖ, hw⟩ := hform w
    have h2 := hKB ϖ w hϖ hw
    have h3 := hrho _ _ h2
    rw [p1bvt_NAB] at h3
    exact Subtype.ext (h3.unique h2)
  · obtain ⟨F, hF, hr'⟩ := p1bz9_ex_form ζ.2
    have h2 := hKB _ _ (p1bvtNA_anti H' hF) (hKA F ζ hF hr')
    have h3 := hrho F ζ hr'
    exact (Subtype.ext (h2.unique h3)).trans hζ
  · obtain ⟨ϖ, hϖ, hw⟩ := hform w
    have h2 := hKA _ _ (p1bvtNB_anti H' hϖ) (hKB ϖ w hϖ hw)
    rw [p1bvt_NAB] at h2
    exact Subtype.ext (h2.unique hw)

end Loc

end GWMemoir
