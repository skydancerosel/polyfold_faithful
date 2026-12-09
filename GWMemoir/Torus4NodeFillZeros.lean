import GWMemoir.Torus4NodeFillZerosChart

/-!
# The zeros of the filled section over `a ≠ 0` and Theorem 1.11 on the nodal charts (torus)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8),
Theorem 4.6 (p. 101), (4.4)–(4.6) and (4.18) (pp. 103–116), on the flat torus
`Q = T^{2n} = E / Λ` with `J = J₀` constant, for the splittings `12 | 34`, `13 | 24`, `14 | 23`.

* `t4fz_glued_const_of_zero`: at a zero `(a, η)` of the filled section, `a ≠ 0`, `R ≥ 8`, the
  glued map `u_a` on `S_a` is constant.  The representative of `∂̄η` is carried by the far part
  of the necks (`t4fz_isFar_D`), so `η` is `J₀`-holomorphic out to `s < R/2 - 3/2`
  (`t4fz_holo_near`); `⊕_a η` is `J₀`-holomorphic on `(1, R - 1) × (0, 1)` by (4.18)
  (`t4fz_gv_holo`); the two overlap for `R > 7`, and Liouville applies (`t4fz_glued_const`).
* **`t4n_fillZerosSa`**: `T4nFillZerosSa` holds, for atlases with all `s₀ⱼ = 1` (such atlases
  exist: `saU_exists_glueAtlas_one`).
* **`t4nfzT_crProps`**, **`memoir_theorem_1_11_torus4_node_fill`**,
  **`torus4_node_index_4_6_fill`**: `CRProps`, Theorem 1.11 and the index `dim E + 2` on the
  nodal chart `12 | 34` of `Z_{0,4}(T^{2n})`, with the fibre representation of
  `GWMemoir.Torus4NodeFibRep`.
* **`t4nfzRT_crProps`**, **`memoir_theorem_1_11_torus4_node_rel_fill`**,
  **`torus4_node_rel_index_4_6_fill`**: the same for every relabelling `σ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle
open Neck (isCutoff_stdCutoff stdCutoff glLength glTwist)
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction Polyfold.StrongPolyfoldBundle

/-! ### 1. The glued map at a zero of the filled section -/

section Glued

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : AlmostComplexStructure E E) {p : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => p)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

/-- The points `σ_x(s, t)` with `s < σ` lie off the far part of the necks. -/
lemma t4fz_near_inl (hA : IsStdNeck A) {σ : ℝ} {x : ℝ × ℝ} (hx : x.1 < σ) (j : Fin A.nn)
    (p' : ℝ × ℝ) (hy : (Sum.inl (nodeU_chart.symm (expPolar x)) : twoSpheres.S) =
      twoSpheres.polar (A.hol j) p') : p'.1 < σ := by
  rw [hA j] at hy
  rcases A.node_cases j with e | e
  · rw [e, polar_nodeChart_inl] at hy
    have h := (expPolar_injOn (nodeU_chart_symm_injective (Sum.inl_injective hy))).1
    rw [← h]; exact hx
  · rw [e, polar_nodeChart_inr] at hy
    exact absurd hy Sum.inl_ne_inr

/-- The points `σ_y(s, t)` with `s < σ` lie off the far part of the necks. -/
lemma t4fz_near_inr (hA : IsStdNeck A) {σ : ℝ} {x : ℝ × ℝ} (hx : x.1 < σ) (j : Fin A.nn)
    (p' : ℝ × ℝ) (hy : (Sum.inr (nodeU_chart.symm (expPolar x)) : twoSpheres.S) =
      twoSpheres.polar (A.hol j) p') : p'.1 < σ := by
  rw [hA j] at hy
  rcases A.node_cases j with e | e
  · rw [e, polar_nodeChart_inl] at hy
    exact absurd hy Sum.inr_ne_inl
  · rw [e, polar_nodeChart_inr] at hy
    have h := (expPolar_injOn (nodeU_chart_symm_injective (Sum.inr_injective hy))).1
    rw [← h]; exact hx

lemma t4fz_chi_symm_expPolar_ne (x : ℝ × ℝ) : nodeU_chart.symm (expPolar x) ≠ pt 2 := by
  rw [← nodeSa_chi_symm_zero]
  exact fun h => expPolar_ne_zero x (nodeU_chart_symm_injective h)

/-- **At a zero `(a, η)` of the filled section, `a ≠ 0`, the glued map on `S_a` is constant**
(memoir (4.4)–(4.6), (4.18), pp. 103–116), for `R = φ(|a|) ≥ 8` and the shifts `s₀ⱼ = 1`. -/
theorem t4fz_glued_const_of_zero (h1 : ∀ j, A.s0 j = 1) {a : ℂ} (ha : a ≠ 0)
    (ha0 : ‖a‖ < glA0 hG) (hhalf : ‖a‖ < 1 / 2) (hR : 8 ≤ glLength a)
    (h : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0)
    (hz : filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h = 0) {η : Section E twoSpheres}
    (hsob : SobInvSec 3 (δ 0) η) (hcs : IsContSection (fun _ => p) η)
    (hm : IsMatchingSection twoSpheres η) (hr : IsRep η h.1) :
    ∃ e : E, nodeSec_u stdCutoff a p η = fun _ => e := by
  set σ : ℝ := glLength a / 2 - 3 / 2
  have hσ : ∀ j, σ + 2 < glLength a / 2 + A.s0 j := fun j => by
    rw [h1 j]; simp only [σ]; linarith
  obtain ⟨hζ1, hζ2⟩ := t4fz_isFar_D J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 h hz hσ
  have hD := t4fz_isFormRep_D J hsm G δ h0 hmono hA hδ hδ0 hG h hcs hr
  have hfc := ((memoir_glued_regular_node_sob isCutoff_stdCutoff p hsob).2 a ha hhalf).2.2.1
  have hnear := fun y hy hyσ => t4fz_holo_near (J := J) twoSpheres_chartsOnto hsm hcs hr hD hζ1
    hζ2 y hy hyσ
  refine t4fz_glued_const isCutoff_stdCutoff ha hhalf hR le_rfl hsob hfc (J.J_J p)
    (fun x hx => hnear _ ((twoSpheres_offNode_iff _).2
      ⟨fun e => t4fz_chi_symm_expPolar_ne x (Sum.inl_injective e), Sum.inl_ne_inr⟩)
      fun j p' _ hy => t4fz_near_inl hA hx j p' hy)
    (fun x hx => hnear _ ((twoSpheres_offNode_iff _).2
      ⟨Sum.inr_ne_inl, fun e => t4fz_chi_symm_expPolar_ne x (Sum.inr_injective e)⟩)
      fun j p' _ hy => t4fz_near_inr hA hx j p' hy)
    fun x hx => t4fz_gv_holo J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 h1 h hz hsob.1 hr hm hx

end Glued

/-! ### 2. `T4nFillZerosSa` on the torus -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : TorusLattice E) (J₀ : E →L[ℝ] E) (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (om : SymplecticForm E (TorusQ L)) (q : TorusQ L)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "JN" => torus4NodeJ J₀ hsq
local notation "JT" => torusJ L J₀ hsq

/-- **The zeros of the filled section over `a ≠ 0` are `J₀`-holomorphic glued maps on `S_a`**
(memoir (4.18), p. 116): `T4nFillZerosSa`, for atlases with all shifts `s₀ⱼ = 1`.  The glued map
is constant (`t4fz_glued_const_of_zero`), so `∂̄_{J₀}` of it is `0` (`t4ns_dbar_sa`). -/
theorem t4n_fillZerosSa (h1 : ∀ j, A.s0 j = 1) :
    T4nFillZerosSa L J₀ hsq om q hsm G δ h0 hmono hA hδ hδ0 hG := by
  intro p hp hz
  obtain ⟨hcs, hm, hr, hsob⟩ := saQEta_spec p
  set η := saQEta p
  have ha := saQCore_half p
  have ha2 : ‖p.1.1‖ < saA2 hG := (t4nb_saA2_eq hG).symm ▸ p.2.1.1
  have ha0 : ‖p.1.1‖ < glA0 hG := ha2.trans_le (saA2_le_a0 hG)
  have hR : 8 ≤ glLength p.1.1 := by
    have := saA1_len hG hp (ha2.trans_le (saA2_le_a1 hG))
    have := saSig_one hG
    linarith
  have hz' : filledOp JN hsm G δ h0 hmono hA hδ hδ0 hG hp ha0 0 p.1.2 = 0 := by
    rw [← fGlue_of_ne JN hsm G δ h0 hmono hA hδ hδ0 hG hp ha0]
    exact hz
  obtain ⟨e, he⟩ := t4fz_glued_const_of_zero JN hsm G δ h0 hmono hA hδ hδ0 hG h1 hp ha0 ha hR
    p.1.2 hz' hsob hcs hm hr
  have hfc := ((memoir_glued_regular_node_sob isCutoff_stdCutoff (nodeQ_c q) hsob).2
    p.1.1 hp ha).2.2.1
  have e1 : saQObj om p = nodeQHGluedSa 3 om isCutoff_stdCutoff le_rfl q hsob (saQ_small p)
      p.1.1 hp ha := by
    rw [saQObj, dif_neg hp]
  have key : ∀ α : StableMap om 4 3 (δ 0), α = nodeQHGluedSa 3 om isCutoff_stdCutoff le_rfl q
      hsob (saQ_small p) p.1.1 hp ha → α.dbar JT = 0 := by
    rintro _ rfl
    refine (t4ns_dbar_sa L hsq q hp ha hfc).trans ?_
    have he' : (nodeSec_u stdCutoff p.1.1 (nodeQ_c q) η : Section E (nodeSa_surf p.1.1 hp ha)) =
        fun _ => e := he
    have hd : dForm (X := nodeSa_surf p.1.1 hp ha) (fun _ => e) = 0 := dForm_const e
    rw [he']
    exact (congrArg (projF J₀) hd).trans (projF_zero J₀)
  exact key _ e1

variable (h1 : ∀ j, A.s0 j = 1) (σ : Equiv.Perm (Fin 4)) (k' : ℕ) (δ' : ℝ)

/-! ### 3. The splitting `12 | 34` -/

section SaQ

local notation "hZ" => t4n_zeros_torus L J₀ hsq om q hsm G δ h0 hmono hA hδ hδ0 hG h1
  (t4n_fillZerosSa L J₀ hsq om q hsm G δ h0 hmono hA hδ hδ0 hG h1)
local notation "FbN" => t4nbFb om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "h339N" => t4nbFb_proposition_3_39 om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "cN" => t4nbCover om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "ιN" => t4nfrRep h1 k' δ' (hZ)
local notation "hdN" => t4nfrRep_dbarInDom h1 k' δ' (hZ)

/-- **`CRProps` on the nodal chart `12 | 34` of `Z_{0,4}(T^{2n})`** (memoir Propositions 4.7,
4.23, 4.25). -/
theorem t4nfzT_crProps : CRProps (FbN) (h339N) (ιN) (hdN) (cN) :=
  t4nfr_crProps om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 k' δ' (hZ)

/-- **Memoir Theorem 1.11 on the nodal chart `12 | 34` of `Z_{0,4}(T^{2n})`** (p. 8): `∂̄_J` is
an sc-Fredholm section with tame germs on `W_Ψ̄ → X_Ψ`. -/
theorem memoir_theorem_1_11_torus4_node_fill :
    ((ofProposition_3_39 (FbN) (h339N)).modelSEP (cN).Ψ).B.IsScFredholmSectionTame
      (dbarFunctor (FbN) (h339N) (ιN) (hdN) (cN)) :=
  memoir_theorem_1_11_torus4_node_zeros om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 k' δ' (hZ)

/-- **Memoir Theorem 4.6 on the nodal chart `12 | 34` of `Z_{0,4}(T^{2n})`** (p. 101): the index
is `dim E + 2 = 2n + 2` at every smooth point. -/
theorem torus4_node_index_4_6_fill
    (o : OrientationRep (dbarSection saQ_tangentFaithful saQ_locallyFaithful (FbN) (h339N) (ιN)
      (hdN) (cN) (t4nfr_crProps om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 k' δ' (hZ))))
    (ho : o.a = sectionRepOfFunctor (gwStructure saQ_tangentFaithful saQ_locallyFaithful (FbN)
      (h339N) (cN)) rfl _
      (dbarFunctor_mem_fredholm (t4nfr_crProps om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 k' δ'
        (hZ))).1) :
    Index_4_6 o (Module.finrank ℝ E + 2) :=
  torus4_node_index_4_6_zeros om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 k' δ' (hZ) o ho

end SaQ

/-! ### 4. The relabelled splittings `13 | 24`, `14 | 23` -/

section Rel

local notation "hZ" => t4n_zeros_torus L J₀ hsq om q hsm G δ h0 hmono hA hδ hδ0 hG h1
  (t4n_fillZerosSa L J₀ hsq om q hsm G δ h0 hmono hA hδ hδ0 hG h1)
local notation "FbR" => t4nbRFb om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "h339R" => t4nbRFb_proposition_3_39 om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "cR" => t4nbRCover om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "ιR" => t4nfrRRep h1 σ k' δ' (hZ)
local notation "hdR" => t4nfrRRep_dbarInDom h1 σ k' δ' (hZ)

/-- **`CRProps` on the relabelled nodal chart `Ψ_σ` of `Z_{0,4}(T^{2n})`**. -/
theorem t4nfzRT_crProps : CRProps (FbR) (h339R) (ιR) (hdR) (cR) :=
  t4nfrR_crProps om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ k' δ' (hZ)

/-- **Memoir Theorem 1.11 on the relabelled nodal chart `Ψ_σ` of `Z_{0,4}(T^{2n})`** (p. 8). -/
theorem memoir_theorem_1_11_torus4_node_rel_fill :
    ((ofProposition_3_39 (FbR) (h339R)).modelSEP (cR).Ψ).B.IsScFredholmSectionTame
      (dbarFunctor (FbR) (h339R) (ιR) (hdR) (cR)) :=
  memoir_theorem_1_11_torus4_node_rel_zeros om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ k' δ' (hZ)

/-- **Memoir Theorem 4.6 on the relabelled nodal chart `Ψ_σ` of `Z_{0,4}(T^{2n})`** (p. 101): the
index is `dim E + 2` at every smooth point. -/
theorem torus4_node_rel_index_4_6_fill
    (o : OrientationRep (dbarSection t4n_tangentFaithful t4n_locallyFaithful (FbR) (h339R) (ιR)
      (hdR) (cR) (t4nfrR_crProps om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ k' δ' (hZ))))
    (ho : o.a = sectionRepOfFunctor (gwStructure t4n_tangentFaithful t4n_locallyFaithful (FbR)
      (h339R) (cR)) rfl _
      (dbarFunctor_mem_fredholm (t4nfrR_crProps om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ k' δ'
        (hZ))).1) :
    Index_4_6 o (Module.finrank ℝ E + 2) :=
  torus4_node_rel_index_4_6_zeros om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ k' δ' (hZ) o ho

end Rel

end GWMemoir
