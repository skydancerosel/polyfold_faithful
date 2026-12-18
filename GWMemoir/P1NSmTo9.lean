import GWMemoir.P1NSmTo8

/-!
# The ghost-bubble chart and the smooth chart: the inputs of the section part as sc-smooth maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

On the overlap the section part of the chart map at `q = (a, η)` is a pointwise function
(`p1nsXiF`, `GWMemoir.P1NSmTo8`) of `a`, of the triple `p` of values at the marked points, of
the point of `S²`, and of two sections of trivial bundles on `S²`:

  `A_q(y) = ψ(Θ_a y) ι η(Θ_a y)`,   `Z_q(y) = nodeSec_G a ζ (Θ_a y)`,

with `ψ = 1 - cut(4/5, 9/10)`, `ζ = p1nsZeta (cut(-1/2, 0)) η` (`GWMemoir.P1NSmTo6`).  This file
produces these inputs as one sc-smooth map of `q` with values in the input space `p1nsX 8` of the
composition operator of `GWMemoir.P1NSmTo5`, over an open set `a ∈ B` around any `a₀` with
`0 < |a₀| < 1/2`.

* `p1nsEnc`: a linear identification of `ℂ × (ℝ²)³` with `ℝ⁸`; `p1nsLamL s`,
  `p1nsLamOp s`: `q ↦ (a, η_q(zᵢ))` in `ℝ⁸`, an sc-operator.
* `p1nsJ`: the multiplier from the blocks of `S² × ℝ²` to those of `S² × ℝ³` (the inclusion
  `p1nsI23` of `ℝ²` in `ℝ³`), with `p1nsJ_isRep`.
* `p1ns_zeta_continuous`, `p1ns_zeta_matching`: the section `ζ` is continuous with matching
  values at the node.
* `p1nsAf`: the section `ψ ι η` of the first sphere; `p1ns_aFam_eq`: the section of
  `p1ns_exists_aFam` for `η₁ = p1nsEta1 ψ η` is `A_q`.
* **`p1ns_exists_inputs`**: near every `a₀` with `0 < |a₀| < 1/2`, for `β = stdCutoff`, an
  sc-smooth map `X` on `{q : a ∈ B}` with `X(q) = (λ(q), v₁, v₂, 0)`, `v₁` representing `A_q`
  and `v₂` representing `ι Z_q`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The finite-dimensional parameters -/

section Lam

lemma p1ns_finrank8 :
    Module.finrank ℝ (ℂ × (Fin 3 → E2)) = Module.finrank ℝ (Fin 8 → ℝ) := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex,
    Module.finrank_fin_fun]
  simp [finrank_euclideanSpace]

/-- **A linear identification of `ℂ × (ℝ²)³` with `ℝ⁸`.** -/
def p1nsEnc : (ℂ × (Fin 3 → E2)) ≃L[ℝ] (Fin 8 → ℝ) :=
  (LinearEquiv.ofFinrankEq _ _ p1ns_finrank8).toContinuousLinearEquiv

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The parameters of `q = (a, η)`**: `(a, η(z₀), η(z₁), η(z₂))` in `ℝ⁸`, `zᵢ` the marked
points of the nodal domain. -/
def p1nsLamL (s : Fin 3) :
    ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 →L[ℝ] (Fin 8 → ℝ) :=
  (p1nsEnc : (ℂ × (Fin 3 → E2)) →L[ℝ] (Fin 8 → ℝ)).comp
    ((ContinuousLinearMap.fst ℝ ℂ ((p1NEuSc hA δ h0 hmono hD) 0)).prod
      (p1nstEvLin hA δ h0 hmono hD s))

lemma p1nsEnc_symm_lam (s : Fin 3)
    (q : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) :
    p1nsEnc.symm (p1nsLamL hA δ h0 hmono hD s q) = (q.1, p1nstEvLin hA δ h0 hmono hD s q) := by
  rw [p1nsLamL, ContinuousLinearMap.comp_apply]
  exact p1nsEnc.symm_apply_apply _

/-- The parameters as an sc-operator into the constant sc-Banach space `ℝ⁸`. -/
def p1nsLamOp (s : Fin 3) :
    ScOperator ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) (ScBanach.const (Fin 8 → ℝ)) :=
  IsScOperator.toScOperator (T₀ := p1nsLamL hA δ h0 hmono hD s) fun n =>
    ⟨(p1nsLamL hA δ h0 hmono hD s).comp
      (((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)).toBase n), fun x => by
        rw [ScBanach.const_toBase]; rfl⟩

lemma p1nsLamOp_zero (s : Fin 3) :
    p1nsLamOp hA δ h0 hmono hD s 0 = p1nsLamL hA δ h0 hmono hD s :=
  IsScOperator.toScOperator_zero _

end Lam

/-! ## 2. From the blocks of `S² × ℝ²` to those of `S² × ℝ³` -/

section J

/-- The inclusion of `ℝ²` in `ℝ³`, read in the fixed bases: `e_l ↦ e_l`. -/
def p1nsI23 : E2 →L[ℝ] E3 :=
  ∑ l : Fin (Module.finrank ℝ E2),
    (LinearMap.toContinuousLinearMap (crd (E := E2) l)).smulRight
      (Module.finBasis ℝ E3 (Fin.castLE (by simp [finrank_euclideanSpace]) l))

lemma crd_p1nsI23 (k : Fin (Module.finrank ℝ E3)) (w : E2) :
    crd k (p1nsI23 w) = ∑ l : Fin (Module.finrank ℝ E2),
      (if k.val = l.val then 1 else 0) * crd l w := by
  simp only [p1nsI23, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap', map_sum,
    map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hb : crd k (Module.finBasis ℝ E3 (Fin.castLE (by simp [finrank_euclideanSpace]) l)) =
      if k.val = l.val then 1 else 0 := by
    rw [crd, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : k.val = l.val
    · rw [if_pos h, if_pos (Fin.ext (by simp [h]))]
    · rw [if_neg h, if_neg fun e => h (by rw [← e]; simp)]
  rw [hb, mul_comm]

lemma crd_p1nsI23_castLE (l : Fin (Module.finrank ℝ E2)) (w : E2) :
    crd (Fin.castLE (by simp [finrank_euclideanSpace]) l : Fin (Module.finrank ℝ E3))
      (p1nsI23 w) = crd l w := by
  rw [crd_p1nsI23, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    rw [if_neg fun e => hb (Fin.ext (by simpa using e.symm)), zero_mul]
  · simp

variable {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

variable (As) in
/-- The coefficients of the multiplier `p1nsJ`: `χ(p) δ_{k l}` on the diagonal of the discs. -/
def p1nsJc (o : SIx (p1nsCst E3 As)) (t : SIx (p1nsCst E2 As)) (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val ∧ o.2.val = t.2.val then chiP p else 0

lemma contDiff_p1nsJc (o : SIx (p1nsCst E3 As)) (t : SIx (p1nsCst E2 As)) :
    ContDiff ℝ ∞ (p1nsJc As o t) := by
  unfold p1nsJc
  split_ifs
  · exact contDiff_chiP
  · exact contDiff_const

lemma tsupport_p1nsJc (o : SIx (p1nsCst E3 As)) (t : SIx (p1nsCst E2 As)) :
    tsupport (p1nsJc As o t) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  unfold p1nsJc
  split_ifs <;> simp [h0]

variable (δs h0s hmonos) in
/-- **The multiplier from `S² × ℝ²` to `S² × ℝ³`** on the blocks of the constant atlases of
`sphere3`. -/
def p1nsJ : ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1nsCst E3 As) δs h0s hmonos) :=
  p1nsMul δs h0s hmonos (p1nsJc As) contDiff_p1nsJc tsupport_p1nsJc

lemma p1ns_discRep_cst3 {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (i : Fin As.nd) (k : Fin (Module.finrank ℝ E'))
    (w : Section E' sphere3) (p : ℝ × ℝ) :
    discRep (p1nsCst E' As) i k w p =
      discCut p * crd k (w (sphere3.discPt (As.center i) (As.ε i) p)) := by
  change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E') (0 : E') (0 : E') (0 : E') _) = _
  rw [tangentCoordChange_self (mem_extChartAt_source _)]

/-- **`p1nsJ` maps the representatives of `w` to those of `ι w`**, `ι = p1nsI23`. -/
theorem p1nsJ_isRep {w : Section E2 sphere3} {v : (blocks (p1nsCst E2 As) δs h0s hmonos) 0}
    (hv : IsRep (A := p1nsCst E2 As) w v) :
    IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (w y)) (p1nsJ δs h0s hmonos 0 v) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (p1nsCst E3 As)).elim j⟩
  filter_upwards [coeFn_p1nsMul (A := p1nsCst E2 As) (A' := p1nsCst E3 As) (p1nsJc As)
      contDiff_p1nsJc tsupport_p1nsJc v (i, k),
    ae_all_iff.2 fun t : SIx (p1nsCst E2 As) => hv.1 t.1 t.2] with p h1 h2
  change (H.val ((p1nsMul δs h0s hmonos (p1nsJc As) contDiff_p1nsJc tsupport_p1nsJc 0 v).1
    (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [h1]
  simp only [discBlock] at h2
  simp only [h2, p1ns_discRep_cst3, crd_p1nsI23]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [p1nsJc, true_and]
    split_ifs with h
    · rw [← mul_assoc, mul_comm (chiP p), discCut_mul_chiP]; ring
    · ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [p1nsJc]
    rw [if_neg fun h => hb (Fin.ext h.1.symm), zero_mul]
  · simp

end J

/-! ## 3. The section `ζ` near the node -/

section Zeta

/-- **`ζ = p1nsZeta χ̃ η` is continuous** for a continuous section `η` along `u₀` and a continuous
`χ̃` vanishing at height `≤ -1/2`. -/
theorem p1ns_zeta_continuous {χt : S2 → ℝ} (hχc : Continuous χt)
    (hχ0 : ∀ y, p1nsHt y ≤ -1 / 2 → χt y = 0) {η : Section E2 twoSpheres}
    (hc : IsContSection p1NFold η) : Continuous (p1nsZeta χt η) := by
  suffices h : Continuous (fun x : S2 ⊕ S2 => p1nsZeta χt η x) from h
  rw [continuous_sum_dom]
  constructor
  · refine continuous_iff_continuousAt.2 fun y₀ => ?_
    by_cases hy : p1nsHt y₀ < -1 / 2
    · have hev : ∀ᶠ y in 𝓝 y₀, p1nsHt y < -1 / 2 :=
        contMDiff_p1nsHt.continuous.continuousAt.eventually_lt continuousAt_const hy
      refine (continuousAt_const (y := (0 : E2))).congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [hev] with y hy'
      change χt y • _ = (0 : E2)
      rw [hχ0 y hy'.le, zero_smul]
    · push Not at hy
      have hy2 : y₀ ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
        p1ns_mem_source_pt2 (by linarith)
      have hso : (extChartAt 𝓘(ℝ, E2) y₀).source ∩ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∈
          𝓝 y₀ :=
        ((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
          ⟨mem_extChartAt_source _, hy2⟩
      have hG : ContinuousAt (fun y : S2 =>
          tangentCoordChange 𝓘(ℝ, E2) y y₀ y (η (Sum.inl y))) y₀ := by
        have h := (hc (Sum.inl y₀)).comp (f := Sum.inl) continuous_inl.continuousAt
        exact h
      have hT : ContinuousAt (tangentCoordChange 𝓘(ℝ, E2) y₀ (pt 2 : S2)) y₀ :=
        (continuousOn_tangentCoordChange y₀ (pt 2 : S2)).continuousAt hso
      refine ((hχc.continuousAt).smul (hT.clm_apply hG)).congr ?_
      filter_upwards [hso] with y hy'
      change χt y • tangentCoordChange 𝓘(ℝ, E2) y₀ (pt 2 : S2) y
          (tangentCoordChange 𝓘(ℝ, E2) y y₀ y (η (Sum.inl y))) =
        χt y • tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y))
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy'.1⟩, hy'.2⟩]
  · refine continuous_iff_continuousAt.2 fun z => ?_
    have h := (hc (Sum.inr z)).comp (f := Sum.inr) continuous_inr.continuousAt
    refine h.congr (Eventually.of_forall fun y => ?_)
    change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) (η (Sum.inr y)) =
      η (Sum.inr y)
    rw [tangentCoordChange_self (mem_extChartAt_source _)]

/-- **`ζ` has matching values at the node** when `η` does and `χ̃(e₂) = 1`. -/
theorem p1ns_zeta_matching {χt : S2 → ℝ} (hχ1 : χt (pt 2) = 1) {η : Section E2 twoSpheres}
    (hm : IsMatchingSection twoSpheres η) : IsMatchingSection twoSpheres (p1nsZeta χt η) := by
  have e : p1nsZeta χt η (Sum.inl (pt 2)) = η (Sum.inl (pt 2)) := by
    change χt (pt 2) • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) _ = _
    rw [hχ1, one_smul, tangentCoordChange_self (mem_extChartAt_source _)]
  have hn : s(Sum.inl (pt 2), Sum.inr (pt 2)) ∈ twoSpheres.nodes := mem_singleton _
  have e2 := hm _ _ hn
  intro x y hxy
  have hxy' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
  rcases Sym2.eq_iff.1 hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [e]; exact e2
  · rw [e]; exact e2.symm

end Zeta

/-! ## 4. The section of the first sphere -/

section Af

/-- The cut-off `ψ = 1 - cut(4/5, 9/10)` of the first multiplier. -/
abbrev p1nsPsi : S2 → ℝ := p1nsCutS' (4 / 5) (9 / 10)

/-- The cut-off `φ = 1 - cut(9/10, 19/20)` of the transfer. -/
abbrev p1nsPhi : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := p1nsCutS' (9 / 10) (19 / 20)

/-- The cut-off `χ̃ = cut(-1/2, 0)` of the second multiplier. -/
abbrev p1nsChit : S2 → ℝ := p1nsCut (-1 / 2) 0

/-- **The section `ψ ι η` of the first sphere** (`ℝ³`-valued). -/
def p1nsAf (η : Section E2 twoSpheres) (y : S2) : E3 := p1nsPsi y • incD y (η (Sum.inl y))

lemma p1nsPsi_eq_one {y : S2} (hy : p1nsHt y ≤ 4 / 5) : p1nsPsi y = 1 := by
  change 1 - p1nsCut (4 / 5) (9 / 10) y = 1
  rw [p1nsCut_eq_zero (by norm_num) hy, sub_zero]

lemma p1nsPsi_eq_zero {y : S2} (hy : 9 / 10 ≤ p1nsHt y) : p1nsPsi y = 0 := by
  change 1 - p1nsCut (4 / 5) (9 / 10) y = 0
  rw [p1nsCut_eq_one (by norm_num) hy, sub_self]

lemma p1nsPhi_eq_one {y : S2} (hy : p1nsHt y ≤ 9 / 10) : p1nsPhi y = 1 := by
  change 1 - p1nsCut (9 / 10) (19 / 20) y = 1
  rw [p1nsCut_eq_zero (by norm_num) hy, sub_zero]

lemma p1nsPhi_near : ∀ᶠ y in 𝓝 (pt 2), p1nsPhi y = 0 := by
  have hc : Continuous p1nsHt := contMDiff_p1nsHt.continuous
  have hm : ∀ᶠ y in 𝓝 (pt 2), (19 / 20 : ℝ) < p1nsHt y :=
    hc.continuousAt.eventually (lt_mem_nhds (by rw [p1nsHt_pt2]; norm_num))
  filter_upwards [hm] with y hy
  change 1 - p1nsCut (9 / 10) (19 / 20) y = 0
  rw [p1nsCut_eq_one (by norm_num) hy.le, sub_self]

lemma p1nsPsi_node (w : ℂ) (hw : ‖w‖ ≤ Real.exp (-2 * Real.pi)) :
    p1nsPsi (nodeU_chart.symm w) = 0 :=
  p1nsPsi_eq_zero (p1ns_ht_neck hw)

lemma p1nsChit_eq_one {y : S2} (hy : 0 ≤ p1nsHt y) : p1nsChit y = 1 :=
  p1nsCut_eq_one (by norm_num) hy

lemma p1nsChit_eq_zero {y : S2} (hy : p1nsHt y ≤ -1 / 2) : p1nsChit y = 0 :=
  p1nsCut_eq_zero (by norm_num) hy

/-- **The transferred section is `A_q`**: `φ(Θ y) η₁(Θ y) + (1 - φ(Θ y)) η₁(e₂) = ψ(Θ y) ι η(Θ y)`
for `η₁ = p1nsEta1 ψ η`. -/
lemma p1ns_aFam_eq (T : S2 → S2) (η : Section E2 twoSpheres) :
    (fun y => p1nsPhi (T y) • p1nsEta1 p1nsPsi η (Sum.inl (T y)) +
      (1 - p1nsPhi (T y)) • p1nsEta1 p1nsPsi η (Sum.inl (pt 2))) =
      fun y => p1nsAf η (T y) := by
  funext y
  have h2 : p1nsEta1 p1nsPsi η (Sum.inl (pt 2)) = 0 := by
    change p1nsPsi (pt 2) • _ = 0
    rw [p1nsPsi_eq_zero (by rw [p1nsHt_pt2]; norm_num), zero_smul]
  rw [h2, smul_zero, add_zero]
  change p1nsPhi (T y) • (p1nsPsi (T y) • incD (T y) (η (Sum.inl (T y)))) = _
  by_cases h : p1nsHt (T y) ≤ 9 / 10
  · rw [p1nsPhi_eq_one h, one_smul]; rfl
  · rw [p1nsAf, p1nsPsi_eq_zero (not_le.1 h).le, zero_smul, smul_zero]

/-- `A` equals `ι η` at height `≤ 4/5`. -/
lemma p1nsAf_far (η : Section E2 twoSpheres) {y : S2} (hy : p1nsHt y ≤ 4 / 5) :
    p1nsAf η y = incD y (η (Sum.inl y)) := by
  rw [p1nsAf, p1nsPsi_eq_one hy, one_smul]

/-- `ζ = Γ η` at height `≥ 1/2` on the first sphere. -/
lemma p1nsZeta_neck (η : Section E2 twoSpheres) {y : S2} (hy : 1 / 2 ≤ p1nsHt y) :
    p1nsZeta p1nsChit η (Sum.inl y) =
      tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)) := by
  change p1nsChit y • _ = _
  rw [p1nsChit_eq_one (by linarith), one_smul]

end Af

/-! ## 5. The inputs as one sc-smooth map -/

section Inputs

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- The section `A_q = ψ ι η_q ∘ Θ_a` at `q = (a, x)`. -/
def p1nsAq (s : Fin 3) (q : ((ScBanach.const ℂ).prod EU) 0) (y : S2) : E3 :=
  p1nsAf (p1NEta hA δ h0 hmono hD q.2) (p1nsTh s q.1 y)

/-- The section `Z_q = nodeSec_G a ζ_q ∘ Θ_a`, `ζ_q = p1nsZeta χ̃ η_q`, at `q = (a, x)`. -/
def p1nsZq (s : Fin 3) (q : ((ScBanach.const ℂ).prod EU) 0) (y : S2) : E2 :=
  nodeSec_G stdCutoff q.1 (p1nsZeta p1nsChit (p1NEta hA δ h0 hmono hD q.2)) (p1nsTh s q.1 y)

include hG h1 in
/-- **The inputs as one sc-smooth map**: for `β = stdCutoff` and `0 < |a₀| < 1/2`, an open
`B ∋ a₀` in `{0 < |a| < 1/2}` and a map `X` into `ℝ⁸ ⊕ (blocks)³`, sc-smooth on `{q : a ∈ B}`,
with `X(q) = (λ(q), v₁, v₂, 0)`, `v₁` representing `A_q` and `v₂` representing `ι Z_q`. -/
theorem p1ns_exists_inputs (s : Fin 3) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ X : ((ScBanach.const ℂ).prod EU) 0 → (p1nsX 8 As δs h0s hmonos) 0,
        IsScSmooth (famDom EU B) X ∧
        ∀ q : ((ScBanach.const ℂ).prod EU) 0, q.1 ∈ B →
          ((X q).1 : Fin 8 → ℝ) = p1nsLamL hA δ h0 hmono hD s q ∧
          IsRep (A := p1nsCst E3 As) (p1nsAq hA δ h0 hmono hD s q) (X q).2.1 ∧
          IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1nsZq hA δ h0 hmono hD s q y))
            (X q).2.2.1 ∧
          (X q).2.2.2 = 0 := by
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁Λ, Ac, hAc, hAcr⟩ := p1ns_exists_aFam (p1nsCst E3 As) δs h0s
    hmonos (p1nsCst E3 A) δ h0 hmono s (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG) p1nsPhi
    p1nsPhi_near ha₀
  obtain ⟨B₂, hB₂o, ha₀B₂, -, Zc, hZc, hZcr⟩ := p1ns_exists_zFam (p1nsCst E2 As) δs h0s
    hmonos (p1nsCst E2 A) δ h0 hmono s (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG)
    (le_refl (1 / 2 : ℝ)) ha₀.1 ha₀.2
  have hBo : IsOpen (B₁ ∩ B₂) := hB₁o.inter hB₂o
  set iEU := (p1n_isScSubspace_Eu hA δ h0 hmono hD).inclOp
  have hψ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nsPsi := (p1nsCutS' (4 / 5) (9 / 10)).contMDiff
  have hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nsChit := contMDiff_p1nsCut _ _
  have hχ0 : ∀ y, p1nsHt y ≤ -1 / 2 → p1nsChit y = 0 := fun y hy => p1nsChit_eq_zero hy
  set M1 := p1nsMul1 hA δ h0 hmono hψ
  set M2 := p1nsMul2 hA δ h0 hmono hχ hχ0
  set F₁ : ℂ → ScOperator EU (blocks (p1nsCst E3 As) δs h0s hmonos) :=
    fun a => (ScOperator.id _).comp ((Ac a).comp (M1.comp iEU))
  set F₂ : ℂ → ScOperator EU (blocks (p1nsCst E3 As) δs h0s hmonos) :=
    fun a => (p1nsJ δs h0s hmonos).comp ((Zc a).comp (M2.comp iEU))
  have hd := isScDomain_famDom (X := EU) hBo
  have hs1 : IsScSmooth (famDom EU (B₁ ∩ B₂)) (famMap F₁) := fun n =>
    (((hAc n).mono inter_subset_left).sandwich (ScOperator.id _) (M1.comp iEU)).isSck hBo
  have hs2 : IsScSmooth (famDom EU (B₁ ∩ B₂)) (famMap F₂) := fun n =>
    (((hZc n).mono inter_subset_right).sandwich (p1nsJ δs h0s hmonos) (M2.comp iEU)).isSck hBo
  have hs0 := (ScOperator.zeroOp ((ScBanach.const ℂ).prod EU)
    (blocks (p1nsCst E3 As) δs h0s hmonos)).isScSmooth hd
  have hsl := (p1nsLamOp hA δ h0 hmono hD s).isScSmooth hd
  refine ⟨B₁ ∩ B₂, hBo, ⟨ha₀B₁, ha₀B₂⟩, fun a ha => hB₁Λ ha.1,
    scPair (p1nsLamOp hA δ h0 hmono hD s 0) (scPair (famMap F₁) (scPair (famMap F₂)
      (ScOperator.zeroOp ((ScBanach.const ℂ).prod EU) (blocks (p1nsCst E3 As) δs h0s hmonos) 0))),
    hsl.scPair hd (hs1.scPair hd (hs2.scPair hd hs0)), fun q hq => ⟨?_, ?_, ?_, rfl⟩⟩
  · change p1nsLamOp hA δ h0 hmono hD s 0 q = _
    rw [p1nsLamOp_zero]
  · have hv := (p1NEta_spec hA δ h0 hmono hD q.2).2.2.1
    have h1r := p1ns_mul1_isRep hA δ h0 hmono hψ h1 p1nsPsi_node hv
    exact p1ns_isRep_congr (p1ns_aFam_eq (fun y => p1nsTh s q.1 y) _) (hAcr q.1 hq.1 _ _ h1r)
  · have hsp := p1NEta_spec hA δ h0 hmono hD q.2
    have h1r := p1ns_mul2_isRep hA δ h0 hmono hχ hχ0 h1
      (fun y hy => p1nsChit_eq_one (by linarith)) hsp.2.2.1
    have hzc := p1ns_zeta_continuous hχ.continuous hχ0 hsp.1
    have hzm := p1ns_zeta_matching (χt := p1nsChit)
      (p1nsChit_eq_one (by rw [p1nsHt_pt2]; norm_num)) hsp.2.1
    exact p1nsJ_isRep (hZcr q.1 hq.2 _ _ h1r hzc hzm)

end Inputs

end GWMemoir
