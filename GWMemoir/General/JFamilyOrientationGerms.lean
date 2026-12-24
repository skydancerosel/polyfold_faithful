import GWMemoir.General.OrientationField
import GWMemoir.General.JFamilyLocalStructures

/-!
# Orientations of two sections which agree on an open set

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the paragraph after Remark 1.13; 2021 book, Definition 6.4.4,
Definitions 6.6.12–6.6.16, Theorem 6.6.13, Definition 12.5.4.

Let `f` and `g` be sc-Fredholm sections of a strong bundle over `X` with `f = g` on an open set `V`.  At the points of `V` the sets
of linearizations agree, the push-forwards along the paths in `V` agree, and therefore a continuous orientation of `f` over `V` is
one of `g`.  Over an ep-groupoid the action of the morphisms is the same as well.

## Main results

* `linSet_eq_of_eqOn`: `Lin(f, x) = Lin(g, x)` for `x ∈ V`.
* `isPush_of_eqOn`, `hasLocalPropagation_of_eqOn`: the push-forwards along paths in `V`.
* `germOr`: the orientation `o` of `f` at `x ∈ V`, as an orientation of `g`; `toChartOr_germOr`, `germOr_apply`.
* **`isContOrOn_germOr`**: it is continuous over `V` if `o` is.
* `orMor_germOr`: it is compatible with the action of the morphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.MPolyfold

noncomputable section

namespace GWMemoir.General

open GWMemoir

universe u v

section Germs

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f g : X → Y} {V : Set X}

/-! ## 1. The linearizations -/

lemma sectionAdd_eq_of_eq {s : X → Y} {x : X} (h : f x = g x) : sectionAdd P f s x = sectionAdd P g s x := by
  by_cases h1 : P (f x) = x ∧ P (s x) = x
  · have h2 : P (g x) = x ∧ P (s x) = x := h ▸ h1
    rw [sectionAdd, sectionAdd, dif_pos h1, dif_pos h2]
    simp only [h]
  · have h2 : ¬(P (g x) = x ∧ P (s x) = x) := h ▸ h1
    rw [sectionAdd, sectionAdd, dif_neg h1, dif_neg h2, h]

lemma linAt_sectionAdd_eq_of_eqOn (hf : B.IsScSmoothSection f) (hg : B.IsScSmoothSection g) (hV : IsOpen V) (hfg : EqOn f g V)
    {s : X → Y} (hs : B.IsScPlusSection s) {c : StrongBundleChart PX P} (hc : B.IsChart c) {x : X} (hxV : x ∈ V)
    (hxc : x ∈ c.φ.source) {z : c.φ.model.E 1} (hz : c.φ.model.E.toBase 1 z = c.φ x) :
    linAt c.U c.R (c.principal (sectionAdd P f s)) z = linAt c.U c.R (c.principal (sectionAdd P g s)) z := by
  have hxO : c.φ x ∈ c.φ.model.O := c.φ.mapsTo_model x hxc
  have hzU : c.φ.model.E.toBase 1 z ∈ c.U := by
    rw [hz]
    exact mem_U_of_mem_O c.isRetraction (by rw [c.r_image]; exact hxO)
  have hr : r c.R (c.φ x) = c.φ x := by
    have h' : c.φ x ∈ r c.R '' c.U := by rw [c.r_image]; exact hxO
    exact r_eq_self c.isRetraction h'
  have hev : ∀ᶠ u in 𝓝[c.U] (c.φ.model.E.toBase 1 z), c.φ.symm (r c.R u) ∈ V := by
    have h1 : ContinuousOn (fun u => c.φ.symm (r c.R u)) c.U :=
      c.φ.continuousOn_invFun.comp (c.isRetraction.baseRetraction c.relOpen).isSc1.isSc0.continuousOn_base fun u hu => c.r_mem_O hu
    refine (h1 _ hzU).eventually (hV.mem_nhds ?_)
    change c.φ.symm (r c.R _) ∈ V
    rw [hz, hr, c.φ.symm_apply_apply hxc]
    exact hxV
  have h := scDeriv_add_affine c.relOpen ((hf.sectionAdd hs).isSc1_principal_comp_r hc)
    ((hg.sectionAdd hs).isSc1_principal_comp_r hc) hzU (c := 0) (D₀ := 0) (hev.mono fun u hu => by
      simp only [comp_apply, StrongBundleChart.principal, sectionAdd_eq_of_eq (P := P) (s := s) (hfg hu), sub_zero,
        ContinuousLinearMap.zero_apply, add_zero])
  rw [add_zero] at h
  exact congrArg (fun T : c.φ.model.E 0 →L[ℝ] c.F 0 => T.comp (rangeS (scDeriv c.U (r c.R) z)).subtypeL) h.symm

/-- **`Lin(f, x) = Lin(g, x)`** when `f = g` near `x`. -/
theorem linSet_eq_of_eqOn (hf : B.IsScSmoothSection f) (hg : B.IsScSmoothSection g) (hV : IsOpen V) (hfg : EqOn f g V)
    {x : X} (hx : x ∈ V) (p : ChartPoint B x) : p.linSet f = p.linSet g := by
  ext L
  refine exists_congr fun s => and_congr_right fun hs => and_congr ?_ ?_
  · rw [IsZeroAt, IsZeroAt, sectionAdd_eq_of_eq (hfg hx)]
  · rw [linAt_sectionAdd_eq_of_eqOn hf hg hV hfg hs p.isChart hx p.mem_source p.toBase_z]

/-! ## 2. The push-forwards -/

section Kernels

variable {Q : Type*} [TopologicalSpace Q] {c : StrongBundleChart PX P} {hc : B.IsChart c} {y : Q → X}
  {hy : ∀ q, y q ∈ c.φ.source} {S : Q → X → Y} {k : ℕ} {s : Fin k → Q → X → Y}
  {Λ : SubspaceFamily Q (c.φ.model.E 0 × (Fin k → ℝ))}

/-- The stabilized kernels along a family of points of `V`. -/
theorem isStabKernels_of_eqOn (hf : B.IsScSmoothSection f) (hg : B.IsScSmoothSection g) (hV : IsOpen V) (hfg : EqOn f g V)
    (hyV : ∀ q, y q ∈ V) (hΛ : IsStabKernels f c hc y hy S s Λ) : IsStabKernels g c hc y hy S s Λ where
  isScPlusSection := hΛ.isScPlusSection
  zero q := by
    rw [IsZeroAt, ← sectionAdd_eq_of_eq (hfg (hyV q))]
    exact hΛ.zero q
  isSection := hΛ.isSection
  exists_lift := hΛ.exists_lift
  spec q x hq hxc z hz T hT φ hφ := hΛ.spec q hq hxc z hz T (fun v => by
    rw [linAt_sectionAdd_eq_of_eqOn hf hg hV hfg (hΛ.isScPlusSection q) hc (hq ▸ hyV q) hxc hz]
    exact hT v) φ hφ

variable [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q]

omit [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q] in
/-- The orientations read in the stabilized kernels. -/
theorem orRay_of_eqOn (hf : B.IsScFredholmSection f) (hg : B.IsScFredholmSection g) (hV : IsOpen V) (hfg : EqOn f g V)
    (hyV : ∀ q, y q ∈ V) (hΛ : IsStabKernels f c hc y hy S s Λ) (q : Q) {x : X} (hq : y q = x) (hx : x ∈ PX.smoothSet)
    (z : c.φ.model.E 1) (hz : c.φ.model.E.toBase 1 z = c.φ x) (o : (chartPt c hc (hq ▸ hy q) z hz).Or f hf)
    (hlin : (chartPt c hc (hq ▸ hy q) z hz).linSet f = (chartPt c hc (hq ▸ hy q) z hz).linSet g) :
    (isStabKernels_of_eqOn hf.isScSmooth hg.isScSmooth hV hfg hyV hΛ).orRay hg q hq hx z hz
        ((chartPt c hc (hq ▸ hy q) z hz).orCongr hf hg hlin o) = hΛ.orRay hf q hq hx z hz o := by
  subst hq
  have h0 : IsZeroAt P (sectionAdd P f (S q)) (y q) := hΛ.zero q
  have h0' : IsZeroAt P (sectionAdd P g (S q)) (y q) :=
    (isStabKernels_of_eqOn hf.isScSmooth hg.isScSmooth hV hfg hyV hΛ).zero q
  exact (chartPt c hc (hy q) z hz).stabRay_orCongr_aux hf hg hlin o
    (T₁ := (chartPt c hc (hy q) z hz).stabT hg (hΛ.isScPlusSection q) h0')
    (T₂ := (chartPt c hc (hy q) z hz).stabT hf (hΛ.isScPlusSection q) h0)
    (ContinuousLinearMap.ext fun v => Subtype.ext (by
      rw [ChartPoint.coe_stabT, ChartPoint.coe_stabT]
      exact congrArg (fun T => T v) (linAt_sectionAdd_eq_of_eqOn hf.isScSmooth hg.isScSmooth hV hfg (hΛ.isScPlusSection q) hc
        (hyV q) (hy q) hz).symm)) _ _ _ _ _ _ _

/-- The push-forward from `a` to `b`. -/
theorem push_of_eqOn (hf : B.IsScFredholmSection f) (hg : B.IsScFredholmSection g) (hV : IsOpen V) (hfg : EqOn f g V)
    (hyV : ∀ q, y q ∈ V) (hΛ : IsStabKernels f c hc y hy S s Λ) (a b : Q) {x₀ x₁ : X} (ha : y a = x₀) (hb : y b = x₁)
    (hx₀ : x₀ ∈ PX.smoothSet) (hx₁ : x₁ ∈ PX.smoothSet) (z₀ : c.φ.model.E 1) (hz₀ : c.φ.model.E.toBase 1 z₀ = c.φ x₀)
    (z₁ : c.φ.model.E 1) (hz₁ : c.φ.model.E.toBase 1 z₁ = c.φ x₁) (o : (chartPt c hc (ha ▸ hy a) z₀ hz₀).Or f hf)
    (h₀ : (chartPt c hc (ha ▸ hy a) z₀ hz₀).linSet f = (chartPt c hc (ha ▸ hy a) z₀ hz₀).linSet g)
    (h₁ : (chartPt c hc (hb ▸ hy b) z₁ hz₁).linSet f = (chartPt c hc (hb ▸ hy b) z₁ hz₁).linSet g) :
    (isStabKernels_of_eqOn hf.isScSmooth hg.isScSmooth hV hfg hyV hΛ).push hg a b ha hb hx₀ hx₁ z₀ hz₀ z₁ hz₁
        ((chartPt c hc (ha ▸ hy a) z₀ hz₀).orCongr hf hg h₀ o) =
      (chartPt c hc (hb ▸ hy b) z₁ hz₁).orCongr hf hg h₁ (hΛ.push hf a b ha hb hx₀ hx₁ z₀ hz₀ z₁ hz₁ o) := by
  rw [IsStabKernels.push_eq_orRay, IsStabKernels.push_eq_orRay]
  simp only [Equiv.trans_apply]
  rw [orRay_of_eqOn hf hg hV hfg hyV hΛ a ha hx₀ z₀ hz₀ o h₀, Equiv.symm_apply_eq,
    orRay_of_eqOn hf hg hV hfg hyV hΛ b hb hx₁ z₁ hz₁ _ h₁, Equiv.apply_symm_apply]

end Kernels

section Push

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]

/-- **A push-forward of `f` along a path in `V` is one of `g`.** -/
theorem isPush_of_eqOn (hf : B.IsScFredholmSection f) (hg : B.IsScFredholmSection g) (hV : IsOpen V) (hfg : EqOn f g V)
    {c : StrongBundleChart PX P} {hc : B.IsChart c} {γ : (Fin 1 → ℝ) → X} (hγc : Continuous γ)
    (hγV : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, γ q ∈ V) {hγ : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, γ q ∈ c.φ.source} {x₀ x₁ : X}
    {h₀ : γ (pt1 0) = x₀} {h₁ : γ (pt1 1) = x₁} {hx₀ : x₀ ∈ c.φ.source} {hx₁ : x₁ ∈ c.φ.source} {hs₀ : x₀ ∈ PX.smoothSet}
    {hs₁ : x₁ ∈ PX.smoothSet} (l₀ : (chartPtOf c hc hx₀ hs₀).linSet f = (chartPtOf c hc hx₀ hs₀).linSet g)
    (l₁ : (chartPtOf c hc hx₁ hs₁).linSet f = (chartPtOf c hc hx₁ hs₁).linSet g)
    {e : (chartPtOf c hc hx₀ hs₀).Or f hf ≃ (chartPtOf c hc hx₁ hs₁).Or f hf}
    (he : IsPush f hf c hc γ hγ h₀ h₁ hx₀ hx₁ hs₀ hs₁ e) :
    IsPush g hg c hc γ hγ h₀ h₁ hx₀ hx₁ hs₀ hs₁
      (((chartPtOf c hc hx₀ hs₀).orCongr hf hg l₀).symm.trans (e.trans ((chartPtOf c hc hx₁ hs₁).orCongr hf hg l₁))) := by
  obtain ⟨S, hS, hz, k, s, hs, Λ, hΛ, rfl⟩ := he
  have hVe : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), γ q ∈ V :=
    (hV.preimage hγc).mem_nhdsSet.2 hγV
  have hyV : ∀ q : Icc (0 : Fin 1 → ℝ) 1, γ q ∈ V := fun q => hγV q q.2
  refine ⟨S, hS, (hz.and hVe).mono fun q hq => ?_, k, s, hs, Λ,
    isStabKernels_of_eqOn hf.isScSmooth hg.isScSmooth hV hfg hyV hΛ, Equiv.ext fun o' => ?_⟩
  · have hq1 := hq.1
    rw [IsZeroAt] at hq1 ⊢
    rw [← hq1]
    refine (sectionAdd_eq_of_eq ?_).symm
    exact Subtype.ext (Prod.ext rfl (hfg hq.2))
  · refine Eq.trans ?_ (push_of_eqOn hf hg hV hfg hyV hΛ ⟨pt1 0, pt1_mem_Icc (left_mem_Icc.2 zero_le_one)⟩
      ⟨pt1 1, pt1_mem_Icc (right_mem_Icc.2 zero_le_one)⟩ h₀ h₁ hs₀ hs₁ (exists_lift_of_smooth c hx₀ hs₀).choose
      (exists_lift_of_smooth c hx₀ hs₀).choose_spec (exists_lift_of_smooth c hx₁ hs₁).choose
      (exists_lift_of_smooth c hx₁ hs₁).choose_spec (((chartPtOf c hc hx₀ hs₀).orCongr hf hg l₀).symm o') l₀ l₁).symm |>.trans ?_
    · rfl
    · exact congrArg _ (((chartPtOf c hc hx₀ hs₀).orCongr hf hg l₀).apply_symm_apply o')

/-- **The local propagation property** in an open subset of `V`. -/
theorem hasLocalPropagation_of_eqOn (hf : B.IsScFredholmSection f) (hg : B.IsScFredholmSection g) (hV : IsOpen V)
    (hfg : EqOn f g V) {c : StrongBundleChart PX P} {hc : B.IsChart c} {U : Set X} (hUV : U ⊆ V)
    (hU : HasLocalPropagation f hf c hc U) : HasLocalPropagation g hg c hc U where
  subset := hU.subset
  exists_isPush γ hγs hγ x₀ x₁ h₀ h₁ hx₀ hx₁ hs₀ hs₁ := by
    obtain ⟨e, he⟩ := hU.exists_isPush γ hγs hγ h₀ h₁ hx₀ hx₁ hs₀ hs₁
    have m₀ : x₀ ∈ V := hUV (h₀ ▸ hγ _ (pt1_mem_Icc (left_mem_Icc.2 zero_le_one)))
    have m₁ : x₁ ∈ V := hUV (h₁ ▸ hγ _ (pt1_mem_Icc (right_mem_Icc.2 zero_le_one)))
    exact ⟨_, isPush_of_eqOn hf hg hV hfg (continuousOn_univ.1 hγs.continuousOn) (fun q hq => hUV (hγ q hq))
      (linSet_eq_of_eqOn hf.isScSmooth hg.isScSmooth hV hfg m₀ _) (linSet_eq_of_eqOn hf.isScSmooth hg.isScSmooth hV hfg m₁ _) he⟩
  eq γ₀ γ₁ hγ₀s hγ₁s hγ₀ hγ₁ x₀ x₁ h₀₀ h₀₁ h₁₀ h₁₁ hx₀ hx₁ hs₀ hs₁ e₀ e₁ he₀ he₁ := by
    have m₀ : x₀ ∈ V := hUV (h₀₀ ▸ hγ₀ _ (pt1_mem_Icc (left_mem_Icc.2 zero_le_one)))
    have m₁ : x₁ ∈ V := hUV (h₀₁ ▸ hγ₀ _ (pt1_mem_Icc (right_mem_Icc.2 zero_le_one)))
    have l₀ := linSet_eq_of_eqOn hg.isScSmooth hf.isScSmooth hV hfg.symm m₀ (chartPtOf c hc hx₀ hs₀)
    have l₁ := linSet_eq_of_eqOn hg.isScSmooth hf.isScSmooth hV hfg.symm m₁ (chartPtOf c hc hx₁ hs₁)
    have h := hU.eq γ₀ γ₁ hγ₀s hγ₁s hγ₀ hγ₁ h₀₀ h₀₁ h₁₀ h₁₁ hx₀ hx₁ hs₀ hs₁ _ _
      (isPush_of_eqOn hg hf hV hfg.symm (continuousOn_univ.1 hγ₀s.continuousOn) (fun q hq => hUV (hγ₀ q hq)) l₀ l₁ he₀)
      (isPush_of_eqOn hg hf hV hfg.symm (continuousOn_univ.1 hγ₁s.continuousOn) (fun q hq => hUV (hγ₁ q hq)) l₀ l₁ he₁)
    refine Equiv.ext fun o => ((chartPtOf c hc hx₁ hs₁).orCongr hg hf l₁).injective ?_
    have h' := congrArg (fun e => e ((chartPtOf c hc hx₀ hs₀).orCongr hg hf l₀ o)) h
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using h'

/-! ## 3. The orientations -/

open scoped Classical in
/-- **The orientation `o` of `f` as an orientation of `g`** at the points of `V`; at the other points any orientation. -/
def germOr (hf : B.IsScFredholmSection f) (hg : B.IsScFredholmSection g) (hsec : B.HasScPlusSectionsThrough) (hV : IsOpen V)
    (hfg : EqOn f g V) (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy) : ∀ y (hy : y ∈ PX.smoothSet), Orx g hg y hy :=
  fun y hy => if h : y ∈ V then
    (chartPtOf (orChart B y) (isChart_orChart y) (mem_orChart y) hy).orCongr hf hg
      (linSet_eq_of_eqOn hf.isScSmooth hg.isScSmooth hV hfg h _) (o y hy)
  else (exists_two_orx hg hy hsec).choose

variable (hf : B.IsScFredholmSection f) (hg : B.IsScFredholmSection g) (hsec : B.HasScPlusSectionsThrough) (hV : IsOpen V)
  (hfg : EqOn f g V) (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy)

omit [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]

/-- `germOr` read in a chart. -/
theorem toChartOr_germOr {y : X} (hy : y ∈ PX.smoothSet) (hyV : y ∈ V) (c : StrongBundleChart PX P) (hc : B.IsChart c)
    (hyc : y ∈ c.φ.source) :
    toChartOr hg hy c hc hyc (germOr hf hg hsec hV hfg o y hy) = (chartPtOf c hc hyc hy).orCongr hf hg
      (linSet_eq_of_eqOn hf.isScSmooth hg.isScSmooth hV hfg hyV _) (toChartOr hf hy c hc hyc (o y hy)) := by
  rw [germOr, dif_pos hyV]
  exact LineOrientation.conj_congrDetOn _ _ _ _ _ _ _ _ _ _ _

/-- **`germOr o` has the values of `o`** at every operator. -/
theorem germOr_apply {y : X} (hy : y ∈ PX.smoothSet) (hyV : y ∈ V) (c : StrongBundleChart PX P) (hc : B.IsChart c)
    (hyc : y ∈ c.φ.source) {L} (h : L ∈ (chartPtOf c hc hyc hy).linSet f) (h' : L ∈ (chartPtOf c hc hyc hy).linSet g) :
    toChartOr hg hy c hc hyc (germOr hf hg hsec hV hfg o y hy) ⟨L, h'⟩ = toChartOr hf hy c hc hyc (o y hy) ⟨L, h⟩ := by
  rw [toChartOr_germOr hf hg hsec hV hfg o hy hyV c hc hyc]
  exact ChartPoint.orCongr_apply _ hf hg _ _ h'

end Push

section Continuity

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]

/-- **A continuous orientation of `f` over `V` is one of `g`.** -/
theorem isContOrOn_germOr (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) (hf : B.IsScFredholmSectionTame f)
    (hg : B.IsScFredholmSectionTame g) (hsec : B.HasScPlusSectionsThrough) (hV : IsOpen V) (hfg : EqOn f g V)
    {o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy}
    (ho : IsContOrOn (orLocalTransport hX hbump hf hsec) V o) :
    IsContOrOn (orLocalTransport hX hbump hg hsec) V
      (germOr hf.toIsScFredholmSection hg.toIsScFredholmSection hsec hV hfg o) := by
  refine isContOrOn_of_local_or hV fun x hxV hx => ?_
  obtain ⟨c, hc, U, hUo, hxU, hU⟩ := theorem_6_6_11 hX hbump hf hx
  have hW : IsOpen (U ∩ V) := hUo.inter hV
  have hUf := hU.mono (inter_subset_left : U ∩ V ⊆ U)
  have hUg := hasLocalPropagation_of_eqOn hf.toIsScFredholmSection hg.toIsScFredholmSection hV hfg inter_subset_right hUf
  refine ⟨U ∩ V, ⟨hxU, hxV⟩, hW, fun γ hγ hγU x₀ x₁ h₀ h₁ hs₀ hs₁ => ?_⟩
  have hγ' := forall_mem_of_forall_pt1_mem hγU
  have m₀ : x₀ ∈ U ∩ V := h₀ ▸ hγ' _ (pt1_mem_Icc (left_mem_Icc.2 zero_le_one))
  have m₁ : x₁ ∈ U ∩ V := h₁ ▸ hγ' _ (pt1_mem_Icc (right_mem_Icc.2 zero_le_one))
  have hx₀ := hU.subset m₀.1
  have hx₁ := hU.subset m₁.1
  have l₀ := linSet_eq_of_eqOn hf.toIsScFredholmSection.isScSmooth hg.toIsScFredholmSection.isScSmooth hV hfg m₀.2
    (chartPtOf c hc hx₀ hs₀)
  have l₁ := linSet_eq_of_eqOn hf.toIsScFredholmSection.isScSmooth hg.toIsScFredholmSection.isScSmooth hV hfg m₁.2
    (chartPtOf c hc hx₁ hs₁)
  obtain ⟨e, he⟩ := hUf.exists_isPush γ hγ hγ' h₀ h₁ hx₀ hx₁ hs₀ hs₁
  have he' := isPush_of_eqOn hf.toIsScFredholmSection hg.toIsScFredholmSection hV hfg (continuousOn_univ.1 hγ.continuousOn)
    (fun q hq => (hγ' q hq).2) l₀ l₁ he
  have k := ho.2 γ hγ (fun s hs => (hγU s hs).2) h₀ h₁ hs₀ hs₁
  rw [orLocalTransport_transport_eq hX hbump hf hsec hUf hW hγ hγ' h₀ h₁ hs₀ hs₁ hx₀ hx₁ he] at k
  simp only [Equiv.trans_apply] at k
  rw [Equiv.symm_apply_eq] at k
  rw [orLocalTransport_transport_eq hX hbump hg hsec hUg hW hγ hγ' h₀ h₁ hs₀ hs₁ hx₀ hx₁ he']
  simp only [Equiv.trans_apply]
  rw [Equiv.symm_apply_eq, toChartOr_germOr _ _ hsec hV hfg o hs₀ m₀.2 c hc hx₀, Equiv.symm_apply_apply, k,
    toChartOr_germOr _ _ hsec hV hfg o hs₁ m₁.2 c hc hx₁]

end Continuity

end Germs

/-! ## 4. The action of the morphisms -/

section Morphisms

variable {A : SEP.{u}} {f g : A.Obj → A.W} {V : Set A.Obj}

set_option maxHeartbeats 1600000 in -- the chosen chart points at `x` and `x'` are unfolded
/-- **The action of the morphisms** on the orientations of `f` and of `g`. -/
theorem orMor_germOr (hF : A.E.IsScFredholmSectionFunctor f) (hG : A.E.IsScFredholmSectionFunctor g)
    (hsec : A.B.HasScPlusSectionsThrough) (hV : IsOpen V) (hfg : EqOn f g V)
    {o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy} (σ : A.Mor) {x x' : A.Obj} (hx : A.X.src σ = x)
    (hx' : A.X.tgt σ = x') (hs : x ∈ A.X.PObj.smoothSet) (hs' : x' ∈ A.X.PObj.smoothSet) (hxV : x ∈ V) (hxV' : x' ∈ V)
    (h : A.E.orMor hF hsec σ hx hx' hs hs' (o x hs) = o x' hs') :
    A.E.orMor hG hsec σ hx hx' hs hs' (germOr hF.2 hG.2 hsec hV hfg o x hs) = germOr hF.2 hG.2 hsec hV hfg o x' hs' := by
  have l := linSet_eq_of_eqOn hF.2.isScSmooth hG.2.isScSmooth hV hfg hxV (orPt A.B x hs)
  have l' := linSet_eq_of_eqOn hF.2.isScSmooth hG.2.isScSmooth hV hfg hxV' (orPt A.B x' hs')
  obtain ⟨T', hT'⟩ := (orPt A.B x' hs').linSet_nonempty hG.2 hs' hsec
  have hT'f := l' ▸ hT'
  have hTf := A.E.morTx_mem hF hsec σ hx hx' hs hs' T' hT'f
  have hTg := A.E.morTx_mem hG hsec σ hx hx' hs hs' T' hT'
  have : ContractibleSpace ((orPt A.B x' hs').linSet g) :=
    ((orPt A.B x' hs').convex_linSet hG.2).contractibleSpace ⟨_, hT'⟩
  have hc : ∀ v, T' (A.E.morTx σ hx hx' hs hs' v) = A.E.morKx σ hx hx' hs hs'
      ((((A.E.morKx σ hx hx' hs hs').symm : _ →L[ℝ] _) ∘L T' ∘L (A.E.morTx σ hx hx' hs hs' : _ →L[ℝ] _)) v) := fun v =>
    ((A.E.morKx σ hx hx' hs hs').apply_symm_apply _).symm
  rw [germOr, germOr, dif_pos hxV, dif_pos hxV', ← h]
  refine LineOrientation.eq_of_apply_eq ⟨T', hT'⟩ ?_
  rw [A.E.orMor_apply hG hsec, ChartPoint.orCongr_apply _ hF.2 hG.2 _ _ hT', A.E.orMor_apply hF hsec]
  refine (LineOrientation.conj_apply (hC' := (orPt A.B x' hs').isFredholm_of_mem_linSet hG.2) _ _ _ _ hTg hT' hc).trans ?_
  refine Eq.trans ?_ (LineOrientation.conj_apply (hC' := (orPt A.B x' hs').isFredholm_of_mem_linSet hF.2)
    _ _ _ _ hTf hT'f hc).symm
  exact congrArg _ (ChartPoint.orCongr_apply _ hF.2 hG.2 l _ hTg)

end Morphisms

end GWMemoir.General
