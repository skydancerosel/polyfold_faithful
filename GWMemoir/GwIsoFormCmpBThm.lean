import GWMemoir.GwIsoFormCmpBDisc

/-!
# Every reading in `ker ⊖̂_a` comes from a regular form, and the fibre `L(q)` is not zero

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10 (p. 9), §2.4
(the hat gluing `Φ̂_a = (⊕̂_a, ⊖̂_a)`, Theorem 2.50, pp. 49–52) and §3.1 (the fibre of p. 66), at
the self-node of `sphereNode` along `u ≡ 0`, on an atlas with stereographic neck charts.

* **`gwIsoCmpB_exists_rep`**: for `f ∈ gwIsoFHG_dom β a 2` (`0 < |a| < 1/2`), the form
  `gwIsoCmp_form J f` (`ξ(∂_s) = f`, `ξ(∂_t) = -J(0) f`) is represented by a block tuple: its
  disc blocks (`gwIsoCmpB_disc`) and neck blocks (`gwIsoCmpB_neck`) lie in `H^{2,δ₀}`.
* **`gwIsoCmpB_form_mem_regA`**: so `gwIsoCmp_form J f ∈ gwIsoCmp_regA`; its reading is `f`, and
  `f` is continuous off `±e₂` since it is locally `H²` there.
* **`gwIsoCmpB_readA`**: the reading `ξ ↦ ξ(∂_s)` is a linear bijection from `gwIsoCmp_regA` onto
  `gwIsoFHG_dom β a 2`; **`gwIsoCmpB_toSa_bijective`**, **`gwIsoCmpB_toSaEquiv`**: the hat gluing
  `ξ ↦ ⊕̂_a(ξ(∂_s))` (`gwIsoCmp_toSa`) is a linear bijection from `gwIsoCmp_regA` onto the
  `(0,1)`-forms on `S_a` that are locally `H²`.
* **`gwIsoCmpB_regA_ne_bot`**: `gwIsoCmp_regA ≠ 0` for `E ≠ 0`; **`gwIsoCmpB_rep_ne_zero`**: a
  regular form `ξ ≠ 0` is not represented by the zero tuple (its neck blocks already see it).
* **`gwIsoCmpB_onto_L`**: over `q = (a, v)`, `a ≠ 0`, every form on `S_a` is `⊕̂_a` of a regular
  form whose vector lies in the fibre `L(q)`; **`gwIsoCmpB_L_ne_zero`**: `L(q)` contains a
  nonzero vector represented by a regular form.
* `gwIsoCmpB_witness`: the hypotheses can be met (`gwIsoCmp_witness`), and then `gwIsoCmp_regA`
  is not zero.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The form of a reading in `ker ⊖̂_a` is regular -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} {a : ℂ} (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

include hβ ha0 ha in
/-- **The form of a reading in `ker ⊖̂_a` is represented by a block tuple.** -/
theorem gwIsoCmpB_exists_rep (hS : gwIso2_IsStd A) {f : S2 → E}
    (hf : f ∈ gwIsoFHG_dom β a 2) :
    ∃ v : (fibreBlocks A δ h0 hmono) 0, IsFormRep (gwIsoCmp_form J f) v := by
  choose ud hud using fun o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E) =>
    gwIsoCmpB_disc J hβ ha0 ha hf o.1 o.2.1 o.2.2 (Neck.δ_nonneg δ h0 hmono 0)
  choose un hun using fun o : Fin A.nn × Fin (Module.finrank ℝ E) =>
    gwIsoCmpB_neck hβ ha0 ha J hS hf o.1 o.2 (Neck.δ_nonneg δ h0 hmono 0)
  exact ⟨(ud, un), fun i d k => hud (i, d, k), fun j k => hun (j, k)⟩

lemma gwIsoCmpB_read_form {f : S2 → E} (hf : f ∈ gwIsoFHG_dom β a 2) :
    gwIsoCmp_read (gwIsoCmp_form J f) = f :=
  gwIsoCmp_read_form J ⟨hf.1, hf.2.1⟩

variable (A δ h0 hmono) in
include hβ ha0 ha in
/-- **Every reading in `ker ⊖̂_a` is the reading of a regular form**: `gwIsoCmp_form J f` is
anti-linear off `±e₂` and `0` there, its reading `f` is continuous and locally `H²` off `±e₂`,
and it is represented by a block tuple. -/
theorem gwIsoCmpB_form_mem_reg (hS : gwIso2_IsStd A) {f : S2 → E}
    (hf : f ∈ gwIsoFHG_dom β a 2) : gwIsoCmp_form J f ∈ gwIsoCmp_reg J A δ h0 hmono := by
  have hr := gwIsoCmpB_read_form J hf
  refine ⟨gwIsoCmp_form_mem J f, fun y _ => ?_, fun y h2 hn => ?_,
    gwIsoCmpB_exists_rep J hβ ha0 ha hS hf⟩
  · rw [hr]; exact (gwIsoCmpB_hloc hβ ha0 ha hf y).continuousAt
  · rw [hr]; exact hf.2.2.1 y h2 hn

variable (A δ h0 hmono) in
include hβ ha0 ha in
/-- **Every reading in `ker ⊖̂_a` is the reading of a regular form in `ker ⊖̂_a`.** -/
theorem gwIsoCmpB_form_mem_regA (hS : gwIso2_IsStd A) {f : S2 → E}
    (hf : f ∈ gwIsoFHG_dom β a 2) : gwIsoCmp_form J f ∈ gwIsoCmp_regA J A δ h0 hmono β a :=
  ⟨gwIsoCmpB_form_mem_reg J A δ h0 hmono hβ ha0 ha hS hf, by
    rw [gwIsoCmpB_read_form J hf]; exact hf⟩

end Rep

/-! ## 2. The reading and the hat gluing are bijections on the regular forms -/

section Equiv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E)))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} {a : ℂ} (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hS : gwIso2_IsStd A)

include hS

/-- **The reading `ξ ↦ ξ(∂_s)` from the regular forms in `ker ⊖̂_a` onto `gwIsoFHG_dom`**, a
linear bijection with inverse `f ↦ gwIsoCmp_form J f`. -/
def gwIsoCmpB_readA : gwIsoCmp_regA J A δ h0 hmono β a ≃ₗ[ℝ] gwIsoFHG_dom (E := E) β a 2 where
  toFun ξ := ⟨gwIsoCmp_read ξ.1, ξ.2.2⟩
  map_add' ξ η := Subtype.ext (gwIsoCmp_read_add ξ.1 η.1)
  map_smul' c ξ := Subtype.ext (gwIsoCmp_read_smul c ξ.1)
  invFun f := ⟨gwIsoCmp_form J f.1, gwIsoCmpB_form_mem_regA J A δ h0 hmono hβ ha0 ha hS f.2⟩
  left_inv ξ := Subtype.ext (gwIsoCmp_form_read J ξ.2.1.1)
  right_inv f := Subtype.ext (gwIsoCmpB_read_form J f.2)

lemma gwIsoCmpB_readA_apply (ξ : gwIsoCmp_regA J A δ h0 hmono β a) :
    (gwIsoCmpB_readA J A δ h0 hmono hβ ha0 ha hS ξ : S2 → E) = gwIsoCmp_read ξ.1 := rfl

lemma gwIsoCmpB_readA_symm_apply (f : gwIsoFHG_dom (E := E) β a 2) :
    ((gwIsoCmpB_readA J A δ h0 hmono hβ ha0 ha hS).symm f : Form E sphereNode) =
      gwIsoCmp_form J f.1 := rfl

/-- **`⊕̂_a` is onto the forms on `S_a`** from the regular forms in `ker ⊖̂_a`. -/
theorem gwIsoCmpB_toSa_surjective : Surjective (gwIsoCmp_toSa J A δ h0 hmono hβ ha0 ha) := by
  intro w
  set ξ := (gwIsoCmpB_readA J A δ h0 hmono hβ ha0 ha hS).symm
    ((gwIsoFH_equiv J hβ ha0 ha 2).symm w)
  refine ⟨ξ, ?_⟩
  rw [gwIsoCmp_toSa_apply]
  have e : (⟨gwIsoCmp_read ξ.1, ξ.2.2⟩ : gwIsoFHG_dom (E := E) β a 2) =
      (gwIsoFH_equiv J hβ ha0 ha 2).symm w :=
    (gwIsoCmpB_readA J A δ h0 hmono hβ ha0 ha hS).apply_symm_apply _
  rw [e, LinearEquiv.apply_symm_apply]

/-- **`⊕̂_a` is a linear bijection** from the regular forms in `ker ⊖̂_a` onto the forms on
`S_a`. -/
theorem gwIsoCmpB_toSa_bijective : Bijective (gwIsoCmp_toSa J A δ h0 hmono hβ ha0 ha) :=
  ⟨gwIsoCmp_toSa_injective J hβ ha0 ha, gwIsoCmpB_toSa_surjective J A δ h0 hmono hβ ha0 ha hS⟩

/-- **The hat gluing on the regular forms**: the linear isomorphism
`ξ ↦ ⊕̂_a(ξ(∂_s))` from `gwIsoCmp_regA` onto the forms on `S_a`. -/
def gwIsoCmpB_toSaEquiv :
    gwIsoCmp_regA J A δ h0 hmono β a ≃ₗ[ℝ] gwIsoFHS_forms J ha0 ha 2 :=
  (gwIsoCmpB_readA J A δ h0 hmono hβ ha0 ha hS).trans (gwIsoFH_equiv J hβ ha0 ha 2)

theorem gwIsoCmpB_toSaEquiv_apply (ξ : gwIsoCmp_regA J A δ h0 hmono β a) :
    gwIsoCmpB_toSaEquiv J A δ h0 hmono hβ ha0 ha hS ξ =
      gwIsoCmp_toSa J A δ h0 hmono hβ ha0 ha ξ := rfl

end Equiv

/-! ## 3. Nontriviality -/

section Ne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma gwIsoCmpB_read_zero : gwIsoCmp_read (0 : Form E sphereNode) = 0 := by
  simpa using gwIsoCmp_read_smul (0 : ℝ) (0 : Form E sphereNode)

/-- A form in `gwIsoCmp_forms` with reading `0` is `0`. -/
lemma gwIsoCmpB_eq_zero_of_read {ξ : Form E sphereNode} (hξ : ξ ∈ gwIsoCmp_forms J)
    (h : gwIsoCmp_read ξ = 0) : ξ = 0 := by
  rw [← gwIsoCmp_form_read J hξ, h, ← gwIsoCmpB_read_zero,
    gwIsoCmp_form_read J (gwIsoCmp_forms J).zero_mem]

variable {β : ℝ → ℝ} {a : ℂ} (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

variable (A δ h0 hmono) in
include hβ ha0 ha in
/-- **The regular forms in `ker ⊖̂_a` are not zero** for `E ≠ 0`: the form of the reading
`(⊕̂_a)⁻¹(c)`, `c ≠ 0` constant on `S_a`. -/
theorem gwIsoCmpB_regA_ne_bot [Nontrivial E] (hS : gwIso2_IsStd A) :
    gwIsoCmp_regA J A δ h0 hmono β a ≠ ⊥ := by
  obtain ⟨f, hf0, -⟩ := gwIsoFH_exists_ne J hβ ha0 ha (k := 2)
  intro h
  have hm := gwIsoCmpB_form_mem_regA J A δ h0 hmono hβ ha0 ha hS f.2
  rw [h, Submodule.mem_bot] at hm
  apply hf0
  have e := gwIsoCmpB_read_form J f.2
  rw [hm, gwIsoCmpB_read_zero] at e
  exact Subtype.ext e.symm

/-- `st(s) e_k*(F(s, t)) = 0` almost everywhere for every `k`, `F` continuous, gives
`F(s, t) = 0` for `s > 0`, `0 < t < 1`. -/
lemma gwIsoCmpB_zero_of_ae {F : ℝ × ℝ → E} (hc : Continuous F)
    (hae : ∀ k : Fin (Module.finrank ℝ E),
      (fun p : ℝ × ℝ => Real.smoothTransition p.1 * crd k (F p)) =ᵐ[cyl] 0)
    {s t : ℝ} (hs : 0 < s) (ht0 : 0 < t) (ht1 : t < 1) : F (s, t) = 0 := by
  refine gwIsoCmp_eq_of_crd fun k => ?_
  have hck : Continuous fun p : ℝ × ℝ => Real.smoothTransition p.1 * crd k (F p) :=
    (Real.smoothTransition.continuous.comp continuous_fst).mul
      ((crd k).continuous_of_finiteDimensional.comp hc)
  have h := eq_zero_of_ae_of_continuousAt (p₀ := (s, t)) ht0 ht1 hck.continuousAt (hae k)
  rw [map_zero]
  exact (mul_eq_zero.1 h).resolve_left (Real.smoothTransition.pos_of_pos hs).ne'

/-- **A regular form represented by the zero tuple is zero**: the neck blocks at `e₂` and at
`-e₂` see the reading on `s > 0` and on `s < 0`, and the reading is continuous off `±e₂`. -/
theorem gwIsoCmpB_eq_zero_of_rep (hS : gwIso2_IsStd A) {ξ : Form E sphereNode}
    (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono) (hr : IsFormRep ξ (0 : (fibreBlocks A δ h0 hmono) 0)) :
    ξ = 0 := by
  set G := gwIsoCmp_read ξ
  have hcG : Continuous (gwIsoCmp_Fp G) := gwIsoCmp_continuous_Fp hξ.2.1
  have hm : s(pt 2, -pt 2) ∈ sphereNode.nodes := rfl
  have hae : ∀ j k, (fun p : ℝ × ℝ => Real.smoothTransition p.1 *
      crd k (gwIsoCmp_Fp (gwIsoCmp_Gn (A.node j) G) p)) =ᵐ[cyl] 0 := fun j k => by
    have h1 := hr.2 j k
    have h2 : fNeckBlock (0 : (fibreBlocks A δ h0 hmono) 0) j k = 0 := rfl
    rw [h2] at h1
    exact (EventuallyEq.of_eq (funext fun p => (gwIsoCmp_neckRep hS j k ξ p).symm)).trans
      (h1.symm.trans val_zero_ae)
  -- the neck at `e₂`: `F = 0` on `s > 0`, `0 < t < 1`
  obtain ⟨j₁, hj₁⟩ := A.nodal_node _ hm (pt 2) (Sym2.mem_mk_left _ _)
  have hpos : ∀ s t, 0 < s → 0 < t → t < 1 → gwIsoCmp_Fp G (s, t) = 0 := by
    intro s t hs h1 h2
    refine gwIsoCmpB_zero_of_ae hcG (fun k => ?_) hs h1 h2
    have := hae j₁ k
    rwa [hj₁, gwIsoCmp_Gn_pt2] at this
  -- the neck at `-e₂`: `F = 0` on `s < 0`, `0 < t < 1`
  obtain ⟨j₂, hj₂⟩ := A.nodal_node _ hm (-pt 2) (Sym2.mem_mk_right _ _)
  have hcA : Continuous (gwIsoCmp_Fp (gwIsoFHG_act G)) := by
    have e : gwIsoCmp_Fp (gwIsoFHG_act G) = fun x => -gwIsoCmp_Fp G (-x) :=
      funext (gwIsoCmp_Fp_act G)
    rw [e]; exact (hcG.comp continuous_neg).neg
  have hneg : ∀ s t, s < 0 → 0 < t → t < 1 → gwIsoCmp_Fp G (s, t) = 0 := by
    intro s t hs h1 h2
    have h := gwIsoCmpB_zero_of_ae hcA (fun k => ?_) (s := -s) (t := 1 - t) (by linarith)
      (by linarith) (by linarith)
    · rw [gwIsoCmp_Fp_act, neg_eq_zero] at h
      have e := gwIsoCmp_Fp_int G s t (-1)
      have e' : (-((-s, 1 - t) : ℝ × ℝ)) = (s, t + ((-1 : ℤ) : ℝ)) := by
        ext <;> simp; ring
      rw [e', e] at h
      exact h
    · have := hae j₂ k
      rwa [hj₂, gwIsoCmp_Gn_neg2] at this
  -- `s = 0` and every `t` by continuity and periodicity
  have hstrip : ∀ s t, 0 < t → t < 1 → gwIsoCmp_Fp G (s, t) = 0 := by
    intro s t h1 h2
    rcases lt_trichotomy s 0 with h | rfl | h
    · exact hneg s t h h1 h2
    · have hF : Continuous fun s' : ℝ => gwIsoCmp_Fp G (s', t) :=
        hcG.comp (continuous_id.prodMk continuous_const)
      have := closure_minimal (s := Ioi (0 : ℝ)) (fun s' hs' => hpos s' t hs' h1 h2)
        (isClosed_eq hF continuous_const)
      rw [closure_Ioi] at this
      exact this (Set.mem_Ici.2 le_rfl)
    · exact hpos s t h h1 h2
  have hall : ∀ x : ℝ × ℝ, gwIsoCmp_Fp G x = 0 := by
    rintro ⟨s, t⟩
    have hcl : ∀ t' ∈ Icc (0 : ℝ) 1, gwIsoCmp_Fp G (s, t') = 0 := by
      have hF : Continuous fun t' : ℝ => gwIsoCmp_Fp G (s, t') :=
        hcG.comp (continuous_const.prodMk continuous_id)
      have := closure_minimal (s := Ioo (0 : ℝ) 1) (fun t' ht' => hstrip s t' ht'.1 ht'.2)
        (isClosed_eq hF continuous_const)
      rwa [closure_Ioo zero_ne_one] at this
    have e := gwIsoCmp_Fp_int G s (Int.fract t) ⌊t⌋
    rw [Int.fract_add_floor] at e
    rw [e]
    exact hcl _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  refine gwIsoCmpB_eq_zero_of_read J hξ.1 (funext fun y => ?_)
  by_cases hy : gwIsoCmp_nd y
  · rcases hy with rfl | rfl
    · exact gwIsoCmp_read_pt2 ξ
    · exact gwIsoCmp_read_neg2 ξ
  · have hy' := gwIsoCmp_not_nd.1 hy
    have := hall (gwIsoCmp_lg y)
    rwa [gwIsoCmp_Fp, gwIsoCmp_P_lg hy'.1 hy'.2] at this

/-- **A nonzero regular form has a nonzero representative.** -/
theorem gwIsoCmpB_rep_ne_zero (hS : gwIso2_IsStd A) {ξ : Form E sphereNode}
    (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono) (hne : ξ ≠ 0)
    {v : (fibreBlocks A δ h0 hmono) 0} (hr : IsFormRep ξ v) : v ≠ 0 := by
  rintro rfl
  exact hne (gwIsoCmpB_eq_zero_of_rep J hS hξ hr)

end Ne

/-! ## 4. The fibre `L(q)` -/

section Len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "DD" => gwIsoFT_data om J S j hD hS hF hδ0 hδ hβ

/-- **Every form on `S_a` is `⊕̂_a` of a regular form whose vector lies in `L(q)`**, over
`q = (a, v)` with `a ≠ 0`. -/
theorem gwIsoCmpB_onto_L (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O)
    (ha0 : q.down.1.1 ≠ 0)
    (w : gwIsoFHS_forms J ha0 (gwIsoKP_a1_half hF q.down.2.1) 2) :
    ∃ (ξ : Form E sphereNode) (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono)
      (v : (fibreBlocks A δ h0 hmono) 0) (hr : IsFormRep ξ v)
      (hA : ξ ∈ gwIsoCmp_regA J A δ h0 hmono β q.down.1.1),
      gwIsoCmp_vec J S j hS hF hβ hξ hr ∈ (DD).rep.L q ∧
        gwIsoCmp_toSa J A δ h0 hmono hβ ha0 (gwIsoKP_a1_half hF q.down.2.1) ⟨ξ, hA⟩ = w := by
  obtain ⟨ξ, hw⟩ := gwIsoCmpB_toSa_surjective J A δ h0 hmono hβ ha0
    (gwIsoKP_a1_half hF q.down.2.1) hS w
  obtain ⟨v, hr⟩ := ξ.2.1.2.2.2
  exact ⟨ξ.1, ξ.2.1, v, hr, ξ.2,
    (gwIsoCmp_mem_L_iff om J S j hD hS hF hδ0 hδ hβ q ha0 ξ.2.1 hr).2 ξ.2, hw⟩

/-- **The fibre `L(q)` is not zero** over `q = (a, v)`, `a ≠ 0`, for `E ≠ 0`: it contains the
nonzero vector of a nonzero regular form in `ker ⊖̂_a`. -/
theorem gwIsoCmpB_L_ne_zero [Nontrivial E] (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O)
    (ha0 : q.down.1.1 ≠ 0) :
    ∃ (ξ : Form E sphereNode) (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono)
      (v : (fibreBlocks A δ h0 hmono) 0) (hr : IsFormRep ξ v),
      ξ ≠ 0 ∧ gwIsoCmp_vec J S j hS hF hβ hξ hr ∈ (DD).rep.L q ∧
        gwIsoCmp_vec J S j hS hF hβ hξ hr ≠ 0 := by
  set ha := gwIsoKP_a1_half hF q.down.2.1
  obtain ⟨ξ, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (gwIsoCmpB_regA_ne_bot J A δ h0 hmono hβ ha0 ha hS)
  obtain ⟨v, hr⟩ := hmem.1.2.2.2
  refine ⟨ξ, hmem.1, v, hr, hne,
    (gwIsoCmp_mem_L_iff om J S j hD hS hF hδ0 hδ hβ q ha0 hmem.1 hr).2 hmem, fun h => ?_⟩
  have hv : v = 0 := by
    have h' := congrArg ULift.down h
    exact congrArg Subtype.val h'
  exact gwIsoCmpB_rep_ne_zero J hS hmem.1 hne hr hv

end Len

/-! ## 5. The hypotheses can be met -/

/-- **The hypotheses can be met** (`gwIsoCmp_witness`), and then the regular forms in
`ker ⊖̂_{a₀}` are not zero, for every `δ` (the space `ℝ⁴` is not zero). -/
theorem gwIsoCmpB_witness :
    ∃ J : AlmostComplexStructure Euc4 Euc4,
      ∃ (A : SectionAtlas (E := Euc4) sphereNode (fun _ => (0 : Euc4))) (_ : gwIso_Sym A)
        (_ : Fin A.nn) (_ : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ) (_ : a₀ ≠ 0)
        (_ : ‖a₀‖ < gwIsoKP_a1 A hF),
        ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ),
          gwIsoCmp_regA J A δ h0 hmono Neck.stdCutoff a₀ ≠ ⊥ := by
  obtain ⟨J, A, S, j, hS, hF, a₀, ha0, ha1, -⟩ := gwIsoCmp_witness
  exact ⟨J, A, S, j, hS, hF, a₀, ha0, ha1, fun δ h0 hmono =>
    gwIsoCmpB_regA_ne_bot J A δ h0 hmono Neck.isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF ha1) hS⟩

end GWMemoir
