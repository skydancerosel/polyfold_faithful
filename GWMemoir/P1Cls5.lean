import GWMemoir.P1Cls4

/-!
# Classification of the solutions of `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the field `diag` of `P1CptFamilies`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
Proposition 3.12 (p. 69) and Remark 4.10: the field `diag` of `P1CptFamilies`
(`GWMemoir.P1CptMain3`) from the normal forms over the small diagonal (`GWMemoir.P1Cls4`).

## The `κ` dichotomy

A normal form at `D₁₂₃` has a ghost cross-ratio `κ ∉ {0, 1}`.  For `ρ > 0`, either `κ` lies in the
compact region `P1cptKRegion ρ` (`ρ ≤ |κ| ≤ ρ⁻¹`, `|κ - 1| ≥ ρ`), or `κ` is near one of the three
ends `0, ∞, 1` of `M̄₀,₄`, where it is the ghost coordinate `κ_m(c(a₂))` of the corner `τ_m`
(`m = 2, 0, 1`) over `a₁ = 0` with a small gluing parameter `a₂ ≠ 0`:

* `|κ - 1| < ρ`: `a₂ = c⁻¹(κ_s(κ))` (`p1ckInv`, `p1ckInv_spec`), `κ = κ_s(c(a₂))`;
* `|κ| < ρ`: `a₂ = c⁻¹(κ_s(1 - κ))`, `κ = κ₂(c(a₂)) = 1 - κ_s(c(a₂))` (`p1cmKap2_eq`);
* `|κ| > ρ⁻¹`: `a₂ = c⁻¹(κ_s(1 - 1/κ))`, `κ = κ₀(c(a₂)) = 1/(1 - κ_s(c(a₂)))` (`p1cmKap0_eq`);

with `|a₂| < r_C` once `ρ ≤ ρ₀(r_C)` (`p1ckRho0`, the bound of `p1cm_iso01_of_kapA`).  The domains
then match (`p1cmIso01F`, `p1cmIso01F_τ0`, `p1cmIso01F_τ2`).

## Main results

* **`p1cls_kap_ends`**: for `0 < ρ ≤ ρ₀(r_C)` and `κ ∉ {0, 1}` outside `P1cptKRegion ρ` there are
  `m` and `a₂ ≠ 0`, `|a₂| < min(r_C, 1/2)`, with `κ_m(c(a₂)) = κ`;
* `P1ClsTNF.rescale`: a normal form at `D₁₂₃` is one in every chart `λ'` with `κ ∈ Λ_{λ'}`;
  `p1cls_TNF_C01`: a normal form at `D₁₂₃` with `κ = κ_m(c(a₂))` is a corner normal form of type
  `01`; `p1cls_iso_C0`: two corner normal forms over `a₁ = 0` with the same `m, a₂` and value are
  isomorphic;
* **`p1cls_diag_nf`**: for `r_C > 0` there is `ρ₁ = min(1/2, ρ₀(r_C))` such that for `0 < ρ ≤ ρ₁`
  every normal form over the small diagonal (`P1ClsDNF`) is a normal form in the chart
  `T_{ρ⁻¹}` with `κ ∈ P1cptKRegion ρ`, or a corner normal form over `a₁ = 0` with `|a₂| < r_C`;
* **`p1cls_diag`**: in the generic setting of `memoir_theorem_1_12_p1_of_smooth`, under
  `P1LabelReflIso L`, if the classes `Θ_T(q, 0, κ)` and `Θ_C(q, 0, a₂)` are classes of objects in
  the normal forms of their charts with value `q`, and the label of every zero over the small
  diagonal is in normal form, then the statement of the field `diag` holds, with
  `ρ₁ = min(1/2, ρ₀(r_C))`;
* **`p1cls_families_nf`**: `P1CptFamilies` with `uniq` (`p1cls_uniq`) and `diag` (`p1cls_diag`)
  both derived from one hypothesis: the label of every zero is in a normal form `P1ClsNF` or
  `P1ClsDNF`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization

noncomputable section

namespace GWMemoir

/-! ## 1. The ends of `κ` -/

section Ends

lemma p1cls_one_add_I_c {a : ℂ} (h0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    1 + Complex.I * nodeSa_c a ≠ 0 :=
  p1cm_one_add_I_mul_ne (by linarith [p1cm_c_lt20 h0 ha])

/-- **The end `κ → 1`**: `a₂ = c⁻¹(κ_s(κ))`. -/
lemma p1cls_end_one {rC ρ : ℝ} (hrC : 0 < rC) (hρ : ρ ≤ p1ckRho0 rC) {κ : ℂ} (h1 : κ ≠ 1)
    (hk : ‖κ - 1‖ < ρ) :
    ∃ a₂ : ℂ, a₂ ≠ 0 ∧ ‖a₂‖ < rC ∧ ‖a₂‖ < 1 / 2 ∧ p1clsKap 1 a₂ = κ :=
  ⟨_, p1ckInv_spec hrC h1 (hk.trans_le hρ)⟩

/-- **The end `κ → 0`**: `a₂ = c⁻¹(κ_s(1 - κ))`, `κ = κ₂(c(a₂)) = 1 - κ_s(c(a₂))`. -/
lemma p1cls_end_zero {rC ρ : ℝ} (hrC : 0 < rC) (hρ : ρ ≤ p1ckRho0 rC) {κ : ℂ} (h0 : κ ≠ 0)
    (hk : ‖κ‖ < ρ) :
    ∃ a₂ : ℂ, a₂ ≠ 0 ∧ ‖a₂‖ < rC ∧ ‖a₂‖ < 1 / 2 ∧ p1clsKap 2 a₂ = κ := by
  have h1 : 1 - κ ≠ 1 := fun e => h0 (by linear_combination -e)
  have hn : ‖(1 - κ) - 1‖ < p1ckRho0 rC := by
    rw [show (1 - κ) - 1 = -κ by ring, norm_neg]; exact hk.trans_le hρ
  obtain ⟨ha0, har, ha2, hk'⟩ := p1ckInv_spec hrC h1 hn
  refine ⟨_, ha0, har, ha2, ?_⟩
  change p1cmKap2 (nodeSa_c (p1ckInv (1 - κ))) = κ
  rw [p1cmKap2_eq (p1cls_one_add_I_c ha0 ha2)]
  change 1 - p1cmKapA (p1ckInv (1 - κ)) = κ
  rw [hk']; ring

/-- **The end `κ → ∞`**: `a₂ = c⁻¹(κ_s(1 - 1/κ))`, `κ = κ₀(c(a₂)) = 1/(1 - κ_s(c(a₂)))`. -/
lemma p1cls_end_inf {rC ρ : ℝ} (hrC : 0 < rC) (hρ0 : 0 < ρ) (hρ : ρ ≤ p1ckRho0 rC) {κ : ℂ}
    (hk : ρ⁻¹ < ‖κ‖) :
    ∃ a₂ : ℂ, a₂ ≠ 0 ∧ ‖a₂‖ < rC ∧ ‖a₂‖ < 1 / 2 ∧ p1clsKap 0 a₂ = κ := by
  have hκ0 : κ ≠ 0 := by
    rintro rfl; rw [norm_zero] at hk; linarith [inv_pos.2 hρ0]
  have h1 : 1 - κ⁻¹ ≠ 1 := fun e => inv_ne_zero hκ0 (by linear_combination -e)
  have hinv : ‖κ⁻¹‖ < ρ := by
    rw [norm_inv]
    exact (inv_lt_comm₀ (norm_pos_iff.2 hκ0) hρ0).2 hk
  have hn : ‖(1 - κ⁻¹) - 1‖ < p1ckRho0 rC := by
    rw [show (1 - κ⁻¹) - 1 = -κ⁻¹ by ring, norm_neg]; exact hinv.trans_le hρ
  obtain ⟨ha0, har, ha2, hk'⟩ := p1ckInv_spec hrC h1 hn
  refine ⟨_, ha0, har, ha2, ?_⟩
  change p1cmKap0 (nodeSa_c (p1ckInv (1 - κ⁻¹))) = κ
  rw [p1cmKap0_eq (p1cls_one_add_I_c ha0 ha2)]
  change 1 / (1 - p1cmKapA (p1ckInv (1 - κ⁻¹))) = κ
  rw [hk', sub_sub_cancel, one_div, inv_inv]

/-- **The ends of `κ`** (`p1cls_kap_ends`): for `r_C > 0` and `0 < ρ ≤ ρ₀(r_C)`, every
`κ ∉ {0, 1}` outside the compact region `P1cptKRegion ρ` is the ghost coordinate `κ_m(c(a₂))` of a
corner `τ_m` over `a₁ = 0`, with `a₂ ≠ 0`, `|a₂| < r_C` and `|a₂| < 1/2`. -/
theorem p1cls_kap_ends {rC ρ : ℝ} (hrC : 0 < rC) (hρ0 : 0 < ρ) (hρ : ρ ≤ p1ckRho0 rC) {κ : ℂ}
    (h0 : κ ≠ 0) (h1 : κ ≠ 1) (hK : ¬ P1cptKRegion ρ κ) :
    ∃ (m : Fin 3) (a₂ : ℂ), a₂ ≠ 0 ∧ ‖a₂‖ < rC ∧ ‖a₂‖ < 1 / 2 ∧ p1clsKap m a₂ = κ := by
  rcases p1cpt_kappa_cases ρ κ with hreg | hk | hk | hk
  · exact absurd hreg hK
  · exact ⟨2, p1cls_end_zero hrC hρ h0 hk⟩
  · exact ⟨0, p1cls_end_inf hrC hρ0 hρ hk⟩
  · exact ⟨1, p1cls_end_one hrC hρ h1 hk⟩

/-- **Witness** for `p1cls_kap_ends`: `κ = 1 + ρ/2` lies outside `P1cptKRegion ρ` and is not `0`
or `1`, for `0 < ρ ≤ 1/2`. -/
theorem p1cls_kap_ends_witness {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) :
    (1 + ((ρ / 2 : ℝ) : ℂ)) ≠ 0 ∧ (1 + ((ρ / 2 : ℝ) : ℂ)) ≠ 1 ∧
      ¬ P1cptKRegion ρ (1 + ((ρ / 2 : ℝ) : ℂ)) := by
  have hn : ‖(1 + ((ρ / 2 : ℝ) : ℂ)) - 1‖ = ρ / 2 := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨fun e => ?_, fun e => ?_, fun h => ?_⟩
  · have := congrArg Complex.re e
    simp at this
    linarith
  · rw [e, sub_self, norm_zero] at hn; linarith
  · have := h.2.2; rw [hn] at this; linarith

end Ends

/-! ## 2. Normal forms over the small diagonal in the charts -/

section NF

variable {k : ℕ} {δ : ℝ}

/-- **A normal form at `D₁₂₃` is one in every chart `λ'` with `κ ∈ Λ_{λ'}`.** -/
theorem P1ClsTNF.rescale {α : StableMap omS2 3 k δ} {l κ : ℂ} {h : P1TripLam l κ} {c : p1Conf3}
    (hα : P1ClsTNF α l κ h c) {l' : ℂ} (h' : P1TripLam l' κ) : P1ClsTNF α l' κ h' c := by
  obtain ⟨f, hf⟩ := hα
  refine ⟨f.trans (p1clsTDomIso h h' _ (p1cls_mob_fix2 (c := c) (c' := c) rfl)), fun x => ?_⟩
  rw [NodalSurface.Iso.trans_apply, ← hf]
  exact p1cls_centreU_comp rfl (fun _ => rfl) (p1clsTDomIso_inr h h' _ _) _

/-- **A normal form at `D₁₂₃` with `κ = κ_m(c(a₂))` is a corner normal form of type `01`.** -/
theorem p1cls_TNF_C01_of {α : StableMap omS2 3 k δ} {m : Fin 3} {a₂ : ℂ} {h0 : a₂ ≠ 0}
    {ha : ‖a₂‖ < 1 / 2} {c : p1Conf3} {l κ : ℂ} {hl : P1TripLam l κ}
    (g : (p1CDom01F (p1cdTau m) a₂ h0 ha).Iso (p1TripDom0F l κ hl))
    (gl : ∀ x, g.φ (Sum.inl x) = Sum.inl x) (hα : P1ClsTNF α l κ hl c) :
    P1ClsC01NF α m a₂ h0 ha c := by
  obtain ⟨f, hf⟩ := hα
  refine ⟨f.trans g.symm, fun x => ?_⟩
  rw [NodalSurface.Iso.trans_apply, ← hf]
  generalize f.φ x = y
  have hgl : ∀ z, g.symm.φ (Sum.inl z) = Sum.inl z := fun z =>
    (congrArg g.symm.φ (gl z)).symm.trans (NodalSurface.Iso.symm_apply_apply g _)
  rcases y with z | z
  · rw [hgl]
  · rcases hy : g.symm.φ (Sum.inr z) with w | w
    · exfalso
      have e : (Sum.inr z : S22) = Sum.inl w :=
        (NodalSurface.Iso.apply_symm_apply g _).symm.trans ((congrArg g.φ hy).trans (gl w))
      exact Sum.inr_ne_inl e
    · rw [p1NCentreU_inr, p1NCentreU_inr]

/-- **A normal form at `D₁₂₃` with `κ = κ_m(c(a₂))` is a corner normal form of type `01`**, for
the three labels. -/
theorem p1cls_TNF_C01 {α : StableMap omS2 3 k δ} {m : Fin 3} {a₂ : ℂ} (h0 : a₂ ≠ 0)
    (ha : ‖a₂‖ < 1 / 2) {c : p1Conf3} {l : ℂ} {hl : P1TripLam l (p1clsKap m a₂)}
    (hα : P1ClsTNF α l (p1clsKap m a₂) hl c) : P1ClsC01NF α m a₂ h0 ha c := by
  fin_cases m
  · exact p1cls_TNF_C01_of (p1cmIso01F_τ0 h0 ha hl) (fun _ => rfl) hα
  · exact p1cls_TNF_C01_of (p1cmIso01F h0 ha hl) (fun _ => rfl) hα
  · exact p1cls_TNF_C01_of (p1cmIso01F_τ2 h0 ha hl) (fun _ => rfl) hα

/-- **Two corner normal forms over `a₁ = 0` with the same label, the same `a₂` and the same value
are isomorphic.** -/
theorem p1cls_iso_C0 {α β : StableMap omS2 3 k δ} {m : Fin 3} {a₂ : ℂ} {c c' : p1Conf3}
    (hα : P1ClsC0NF α m a₂ c) (hβ : P1ClsC0NF β m a₂ c') (h2 : p1Pt c 2 = p1Pt c' 2) :
    Nonempty (α.Iso β) := by
  rcases hα with ⟨hz0, hα⟩ | ⟨h0, ha, hα⟩ <;> rcases hβ with ⟨hz, hβ⟩ | ⟨h0', ha', hβ⟩
  · exact p1cls_iso_C hα hβ h2
  · exact absurd hz0 h0'
  · exact absurd hz h0
  · obtain ⟨l, hl⟩ := p1cls_kap_lam m h0 ha
    exact p1cls_iso_T (p1cls_C01_T hl hα) (p1cls_C01_T hl hβ) h2

/-- **The normal forms over the small diagonal in the charts** (`p1cls_diag_nf`): for `r_C > 0`
and `ρ₁ = min(1/2, ρ₀(r_C))`, for every `0 < ρ ≤ ρ₁` every normal form over the small diagonal is
* a normal form in the chart `T_{ρ⁻¹}` at `D₁₂₃` with `κ ∈ P1cptKRegion ρ` (so `κ ∈ Λ_{ρ⁻¹}`), or
* a corner normal form over `a₁ = 0` with label `τ_m` and `|a₂| < r_C`
(the chain for `a₂ = 0`, type `01` for `a₂ ≠ 0`), with the same `c`. -/
theorem p1cls_diag_nf {rC : ℝ} (hrC : 0 < rC) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ min (1 / 2) (p1ckRho0 rC)) {α : StableMap omS2 3 k δ} (hα : P1ClsDNF α) :
    (∃ (κ : ℂ) (hκ : P1cptKRegion ρ κ) (c : p1Conf3),
        P1ClsTNF α ((ρ : ℂ))⁻¹ κ (p1cpt_kappa_region_lam_inv hρ0 (by
          linarith [min_le_left (1 / 2 : ℝ) (p1ckRho0 rC)]) hκ) c) ∨
      ∃ (m : Fin 3) (a₂ : ℂ) (c : p1Conf3), ‖a₂‖ < rC ∧ P1ClsC0NF α m a₂ c := by
  rcases hα with ⟨l, κ, h, c, hc⟩ | ⟨m, c, hc⟩
  · by_cases hK : P1cptKRegion ρ κ
    · exact Or.inl ⟨κ, hK, c, hc.rescale _⟩
    · obtain ⟨m, a₂, ha0, har, ha2, e⟩ :=
        p1cls_kap_ends hrC hρ0 (hρ.trans (min_le_right _ _)) h.1 h.2.1 hK
      subst e
      exact Or.inr ⟨m, a₂, c, har, Or.inr ⟨ha0, ha2, p1cls_TNF_C01 ha0 ha2 hc⟩⟩
  · exact Or.inr ⟨m, 0, c, by rwa [norm_zero], Or.inl ⟨rfl, hc⟩⟩

/-- `ρ₁ = min(1/2, ρ₀(r_C)) > 0`. -/
lemma p1cls_rho1_pos (rC : ℝ) : 0 < min (1 / 2 : ℝ) (p1ckRho0 rC) :=
  lt_min (by norm_num) (p1ckRho0_pos rC)

end NF

/-! ## 3. The field `diag` -/

section GW

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {k : ℕ} {δ : ℝ} {k' : ℕ} {δ' : ℝ}
variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  {hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel omS2 3 k δ C}
  {ιV : FibreRepresentation omS2 3 k δ L V.toBanachFunctor jStd k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

/-- **The field `diag` of `P1CptFamilies` from the normal forms** (`p1cls_diag`): under
`P1LabelReflIso L`, if
* `hT`: every class `Θ_T(i, j, λ)(q, 0, κ)` on the domain `P1cmTDom` is the class of an object
  whose label is a normal form at `D₁₂₃` in the chart `λ` with cross-ratio `κ` and value `q`,
* `hC`: every class `Θ_C(m, i, j)(q, 0, a₂)` on the domain `P1cmCDom` is the class of an object
  whose label is a corner normal form over `a₁ = 0` with label `τ_m`, parameter `a₂` and value `q`,
* `hnf`: the label of every zero over the small diagonal is in a normal form `P1ClsDNF`,
then for every `r_C > 0`, with `ρ₁ = min(1/2, ρ₀(r_C))`, every zero `x` with marked values
`(q, q, q)` has the class `Θ_T(i, j, ρ⁻¹)(q, 0, κ)` for some `κ ∈ P1cptKRegion ρ`, or the class
`Θ_C(m, i, j)(q, 0, a₂)` for some `m` and `|a₂| < r_C`, for all `0 < ρ ≤ ρ₁` and all anchors
`(e_i, e_j, q) ∈ Conf₃`.  This is the statement of the field `diag`. -/
theorem p1cls_diag (hL : P1LabelReflIso L)
    (Θt : Fin 3 → Fin 3 → ℂ → S2 × ℂ × ℂ → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace)
    (Θc : Fin 3 → Fin 3 → Fin 3 → S2 × ℂ × ℂ → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace)
    (hT : ∀ (i j : Fin 3) (l : ℂ) (q : S2) (κ : ℂ) (hz : P1cmTDom i j l (q, 0, κ)),
      ∃ y : (gwStructure hTF hLF Fb h339 c).A.Obj,
        (gwStructure hTF hLF Fb h339 c).A.X.π y = Θt i j l (q, 0, κ) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (p1clsLab L c y) l κ hz.2.2 b)
    (hC : ∀ (m i j : Fin 3) (q : S2) (a₂ : ℂ), P1cmCDom i j (q, 0, a₂) →
      ∃ y : (gwStructure hTF hLF Fb h339 c).A.Obj,
        (gwStructure hTF hLF Fb h339 c).A.X.π y = Θc m i j (q, 0, a₂) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (p1clsLab L c y) m a₂ b)
    (hnf : ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      P1cmDiag (p1cmEv hTF hLF Fb h339 L c x) → P1ClsDNF (p1clsLab L c x)) :
    ∀ rC > (0 : ℝ), ∃ ρ₁ > (0 : ℝ), ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∀ (i j : Fin 3) (q : S2),
      (pt i, pt j, q) ∈ p1Conf3 → ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
        p1cmEv hTF hLF Fb h339 L c x = (q, q, q) →
        (∃ κ, P1cptKRegion ρ κ ∧
            (gwStructure hTF hLF Fb h339 c).A.X.π x = Θt i j ((ρ : ℂ))⁻¹ (q, 0, κ)) ∨
          (∃ (m : Fin 3) (a₂ : ℂ), ‖a₂‖ < rC ∧
            (gwStructure hTF hLF Fb h339 c).A.X.π x = Θc m i j (q, 0, a₂)) := by
  intro rC hrC
  refine ⟨_, p1cls_rho1_pos rC, fun ρ hρ0 hρ i j q hq x hx hev => ?_⟩
  have hdiag : P1cmDiag (p1cmEv hTF hLF Fb h339 L c x) := by rw [hev]; exact ⟨rfl, rfl⟩
  have hev' : p1cmObjEv (p1clsLab L c x) = (q, q, q) := (p1cls_ev_eq x).symm.trans hev
  have hval : ∀ b : p1Conf3, (∀ i, (p1clsLab L c x).u ((p1clsLab L c x).dom.marked i) =
      p1Pt b 2) → p1Pt b 2 = q := fun b hb => by
    have e := congrArg Prod.fst hev'
    rw [← hb 0]; exact e
  rcases p1cls_diag_nf hrC hρ0 hρ (hnf x hx hdiag) with ⟨κ, hκ, b, hb⟩ | ⟨m, a₂, b, ha, hb⟩
  · have hz : P1cmTDom i j ((ρ : ℂ))⁻¹ (q, 0, κ) :=
      ⟨hq, by rw [norm_zero]; norm_num, p1cpt_kappa_region_lam_inv hρ0
        (by linarith [min_le_left (1 / 2 : ℝ) (p1ckRho0 rC)]) hκ⟩
    obtain ⟨y, hy, b', hb'q, hb'⟩ := hT i j _ q κ hz
    refine Or.inl ⟨κ, hκ, ?_⟩
    rw [← hy]
    exact p1cls_pi_eq_of_iso hL (p1cls_iso_T hb hb' ((hval b (p1cls_TNF_val hb)).trans hb'q.symm))
  · have ha2 : ‖a₂‖ < 1 / 2 := by
      rcases hb with ⟨rfl, -⟩ | ⟨-, ha2, -⟩
      · rw [norm_zero]; norm_num
      · exact ha2
    obtain ⟨y, hy, b', hb'q, hb'⟩ := hC m i j q a₂ ⟨hq, by rw [norm_zero]; norm_num, ha2⟩
    refine Or.inr ⟨m, a₂, ha, ?_⟩
    rw [← hy]
    exact p1cls_pi_eq_of_iso hL
      (p1cls_iso_C0 hb hb' ((hval b (p1cls_C0NF_val hb)).trans hb'q.symm))

/-- **`P1CptFamilies` with `uniq` and `diag` from the normal forms** (`p1cls_families_nf`): the
families, continuity and solution fields as given; under `P1LabelReflIso L`, if the label of every
zero is in a normal form off the small diagonal (`P1ClsNF`) or over it (`P1ClsDNF`), and the
classes `Θ_T(q, 0, κ)`, `Θ_C(q, 0, a₂)` are classes of objects in the normal forms of their charts
(`hT`, `hC` of `p1cls_diag`), then `uniq` holds (`p1cls_uniq`) and `diag` holds (`p1cls_diag`). -/
def p1cls_families_nf
    (Θs : S2 × S2 × S2 → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace)
    (Θn : Fin 3 → Fin 3 → S2 × S2 × ℂ → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace)
    (Θt : Fin 3 → Fin 3 → ℂ → S2 × ℂ × ℂ → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace)
    (Θc : Fin 3 → Fin 3 → Fin 3 → S2 × ℂ × ℂ → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace)
    (cont_s : ContinuousOn Θs (p1Conf3 : Set (S2 × S2 × S2)))
    (cont_n : ∀ s m, ContinuousOn (Θn s m) {z | P1cmNDom m z})
    (cont_t : ∀ i j l, ContinuousOn (Θt i j l) {z | P1cmTDom i j l z})
    (cont_c : ∀ m i j, ContinuousOn (Θc m i j) {z | P1cmCDom i j z})
    (sol_s : ∀ p ∈ (p1Conf3 : Set (S2 × S2 × S2)), ∃ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      (gwStructure hTF hLF Fb h339 c).A.X.π x = Θs p ∧ p1cmEv hTF hLF Fb h339 L c x = p)
    (sol_n : ∀ s m z, P1cmNDom m z → ∃ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      (gwStructure hTF hLF Fb h339 c).A.X.π x = Θn s m z ∧
        p1cptNP s (p1cmEv hTF hLF Fb h339 L c x) = p1cmNTrip m z)
    (sol_t : ∀ i j l z, P1cmTDom i j l z → ∃ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      (gwStructure hTF hLF Fb h339 c).A.X.π x = Θt i j l z ∧
        p1cmEv hTF hLF Fb h339 L c x = p1cmTCfg i j l z)
    (sol_c : ∀ m i j z, P1cmCDom i j z → ∃ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      (gwStructure hTF hLF Fb h339 c).A.X.π x = Θc m i j z ∧
        p1cptCP m (p1cmEv hTF hLF Fb h339 L c x) = p1cmCTrip i j z)
    (hL : P1LabelReflIso L)
    (hT : ∀ (i j : Fin 3) (l : ℂ) (q : S2) (κ : ℂ) (hz : P1cmTDom i j l (q, 0, κ)),
      ∃ y : (gwStructure hTF hLF Fb h339 c).A.Obj,
        (gwStructure hTF hLF Fb h339 c).A.X.π y = Θt i j l (q, 0, κ) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (p1clsLab L c y) l κ hz.2.2 b)
    (hC : ∀ (m i j : Fin 3) (q : S2) (a₂ : ℂ), P1cmCDom i j (q, 0, a₂) →
      ∃ y : (gwStructure hTF hLF Fb h339 c).A.Obj,
        (gwStructure hTF hLF Fb h339 c).A.X.π y = Θc m i j (q, 0, a₂) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (p1clsLab L c y) m a₂ b)
    (hnf : ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      P1ClsNF (p1clsLab L c x) ∨ P1ClsDNF (p1clsLab L c x)) :
    P1CptFamilies hTF hLF Fb h339 L ιV hd c :=
  p1cls_families Θs Θn Θt Θc cont_s cont_n cont_t cont_c sol_s sol_n sol_t sol_c hL
    (fun x hx => (hnf x hx).imp_right fun h => (p1cls_ev_eq x).symm ▸ p1cls_DNF_diag h)
    (p1cls_diag hL Θt Θc hT hC fun x hx hdiag =>
      (hnf x hx).resolve_left fun h => p1cls_nf_not_diag h ((p1cls_ev_eq x) ▸ hdiag))

end GW

end GWMemoir
