import GWMemoir.H257Data

/-!
# Theorem 2.57 for `h > 0`: the map `Φ` and the reduction to `h = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(pp. 57–58), for embeddings `φ_(a,v) : Z_a(-h) → Z'_b`, `h > 0`, read as in
`GWMemoir.H257Data`.

**The map.**  `Φ(a, v, ξ) = η` solves `⊕_{a'}(η) = ⊕'_b(ξ) ∘ φ` on `Z_{a'} ≅ Z_a(-h)` and
`⊖_{a'}(η) = 0` (`a ≠ 0`), `η^± = ξ^± ∘ φ^±` (`a = 0`), where `a' = α_h(a)` and `φ^±` is written
in the coordinates `σ = s - h`, `σ' = s' + h` (`h257_Φ`).  `MemoirTheorem257H`: `Φ` is sc-smooth
on `(D_ε × V) ⊕ E'`.

**The reduction.**  `Φ_D(a, v, ξ) = Φ_{D'}(α_h(a), v, ξ)` for the shifted data `D' = h257_shift D`
of the case `h = 0`, and `(a, v, ξ) ↦ (α_h(a), v, ξ)` is sc-smooth (`α_h` is smooth on
`|a| < ρ_h`).  So Theorem 2.57 for `D'` gives Theorem 2.57 for `D`
(`memoir_theorem_2_57_h_of_shift`).

## Main results

* `memoir_theorem_2_57_h_of_shift`.
* `memoir_theorem_2_57_h_transRot`, `memoir_theorem_2_57_h_lipNormalForm`,
  `memoir_theorem_2_57_h_smallNormalForm`: Theorem 2.57 for `h > 0` when the shifted data are a
  translation-rotation family, respectively satisfy the hypotheses of
  `memoir_theorem_2_57_lipNormalForm`, `memoir_theorem_2_57_smallNormalForm`.
* `h257_unshift`, `memoir_theorem_2_57_h_unshift`: a family of the case `h = 0` restricted to
  `Z_a(-h)`, written in the coordinates `σ`, `σ'`; Theorem 2.57 for it follows from Theorem 2.57
  for the original family.
* `h257_shiftData_theorem`: for every `h > 0`, Theorem 2.57 holds for the family with
  `φ⁺(s) = s - h + c(a')`, `φ⁻(s') = s' + h - c(a')`, `b(a) = a'/(1 + c₁(a'))`, `a' = α_h(a)`
  (`GWMemoir.Neck.Trans257.em257_shiftData`, restricted to `Z_a(-h)`).
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

section Phi

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "Ep" => scPair δ h0 hmono

variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {h : ℝ}

/-- **The map `Φ` of Theorem 2.57 for `h > 0`**, `(a, v, ξ) ↦ η`: the solution of the equations
for the parameter `α_h(a)` and the maps `σ ↦ φ⁺(σ + h)`, `σ' ↦ φ⁻(σ' - h)`. -/
def h257_Φ (D : h257_Data W h) (q : ((ScBanach.const (ℂ × W)).prod Ep) 0) : Ep 0 :=
  tr257_sol δ h0 hmono hβ hβ' (h257_α h q.1.1) (D.b q.1)
    (tr257_cylMap fun z => D.Fp q.1 (z + h)) (tr257_cylMap fun z => D.Fm q.1 (z - h)) q.2

/-- **Theorem 2.57 for `h > 0`**, as a statement: `Φ` is sc-smooth on `(D_ε × V) ⊕ E'`. -/
def MemoirTheorem257H (D : h257_Data W h) : Prop :=
  IsScSmooth (famDom Ep D.dom) (h257_Φ δ h0 hmono hβ hβ' D)

/-- `(a, v, ξ) ↦ (α_h(a), v, ξ)`. -/
def h257_Γ (h : ℝ) (q : ((ScBanach.const (ℂ × W)).prod Ep) 0) :
    ((ScBanach.const (ℂ × W)).prod Ep) 0 :=
  ((h257_α h q.1.1, q.1.2), q.2)

lemma h257_isScDomain_dom {ε : ℝ} {V : Set W} (hV : IsOpen V) :
    IsScDomain (ScBanach.const (ℂ × W)) (tr257_dom ε V) := by
  have := (isScDomain_univ (ScBanach.const (ℂ × W))).inter_isOpen (h257_isOpen_dom (ε := ε) hV)
  rwa [univ_inter] at this

/-- **`(a, v, ξ) ↦ (α_h(a), v, ξ)` is sc-smooth** on `{|a| < ε} × V ⊕ E'`, `ε ≤ ρ_h`. -/
lemma h257_isScSmooth_Γ (hh : 0 ≤ h) {ε : ℝ} (hερ : ε ≤ h257_ρ h) {V : Set W} (hV : IsOpen V) :
    IsScSmooth (famDom Ep (tr257_dom ε V)) (h257_Γ δ h0 hmono h) := by
  have hU := isScDomain_famDom (X := Ep) (h257_isOpen_dom (ε := ε) hV)
  have : FiniteDimensional ℝ ((ScBanach.const (ℂ × W)) 0) :=
    (inferInstance : FiniteDimensional ℝ (ℂ × W))
  have hgs : ContDiffOn ℝ ∞ (fun p : ℂ × W => (h257_α h p.1, p.2)) (tr257_dom ε V) :=
    ((h257_contDiffOn_α hh).comp contDiffOn_fst fun p hp =>
      (show ‖p.1‖ < h257_ρ h from lt_of_lt_of_le hp.1 hερ)).prodMk contDiffOn_snd
  have hg : IsScSmooth (E := ScBanach.const (ℂ × W)) (F := ScBanach.const (ℂ × W))
      (tr257_dom ε V)
      (fun p : (ScBanach.const (ℂ × W)) 0 => ((h257_α h p.1, p.2) : (ScBanach.const (ℂ × W)) 0)) :=
    isScSmooth_of_contDiffOn_const_finiteDim (h257_isScDomain_dom hV) hgs
  have h1 := IsScSmooth.comp (E := (ScBanach.const (ℂ × W)).prod Ep)
    (F := ScBanach.const (ℂ × W)) (G := ScBanach.const (ℂ × W)) (U := famDom Ep (tr257_dom ε V))
    (V := tr257_dom ε V)
    (g := fun p : (ScBanach.const (ℂ × W)) 0 => ((h257_α h p.1, p.2) : (ScBanach.const (ℂ × W)) 0))
    (f := ScBanach.prodFstOp (ScBanach.const (ℂ × W)) Ep 0) hU (h257_isScDomain_dom hV) hg
      ((ScBanach.prodFstOp (ScBanach.const (ℂ × W)) Ep).isScSmooth hU) fun q hq => hq
  exact IsScSmooth.scPair hU h1 ((ScBanach.prodSndOp (ScBanach.const (ℂ × W)) Ep).isScSmooth hU)

/-- **Theorem 2.57 for `h > 0` from Theorem 2.57 for the shifted data.** -/
theorem memoir_theorem_2_57_h_of_shift (D : h257_Data W h)
    (hT : MemoirTheorem257 δ h0 hmono hβ hβ' (h257_shift D)) :
    MemoirTheorem257H δ h0 hmono hβ hβ' D := by
  have hh := D.h_pos.le
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  have hV := isScDomain_famDom (X := Ep) (h257_shift D).isOpen_dom
  have h1 := IsScSmooth.comp hU hV hT (h257_isScSmooth_Γ δ h0 hmono hh D.ε_le D.isOpen_V)
    fun q hq => ⟨h257_norm_α_lt hh D.ε_pos D.ε_le hq.1, hq.2⟩
  refine IsScSmooth.congr hU (fun q hq => ?_) h1
  have hq' : q.1 ∈ D.dom := hq
  have hok : h257_Ok h q.1.1 := h257_ok_of_le hh (hq'.1.le.trans D.ε_le)
  have e : ((h257_A h (h257_α h q.1.1), q.1.2) : ℂ × W) = q.1 := by rw [h257_A_α hh hok]
  simp only [Function.comp_apply, tr257_Φ, h257_Φ, h257_shift, h257_Γ, e]

/-- **Theorem 2.57 for `h > 0`, translation-rotation case**: the shifted data are a
translation-rotation family. -/
theorem memoir_theorem_2_57_h_transRot (hδ : 0 < δ 0) {D : h257_Data W h}
    {c θp θm : ℂ × W → ℝ} (hT : tr257_IsTransRot (h257_shift D) c θp θm) :
    MemoirTheorem257H δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_h_of_shift δ h0 hmono hβ hβ' D
    (memoir_theorem_2_57_transRot_two_cutoffs δ h0 hmono hβ hβ' hδ hT)

/-- **Theorem 2.57 for `h > 0`, normal form with Lipschitz remainders**. -/
theorem memoir_theorem_2_57_h_lipNormalForm (hδ : 0 < δ 0) {D : h257_Data W h} {Δ : ℝ}
    {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}
    (hE : lift257_Ext (h257_shift D) Δ dp dm rp rm)
    (hM : lift257_MidHyp (h257_shift D) dp dm rp rm) :
    MemoirTheorem257H δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_h_of_shift δ h0 hmono hβ hβ' D
    (memoir_theorem_2_57_lipNormalForm δ h0 hmono hβ hβ' hδ hE hM)

/-- **Theorem 2.57 for `h > 0`, normal form with `C¹`-small remainders**. -/
theorem memoir_theorem_2_57_h_smallNormalForm (hδ : 0 < δ 0) {D : h257_Data W h} {Δ : ℝ}
    {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}
    (hN : em257_NormalForm (h257_shift D) Δ dp dm rp rm) (hdp : ContDiff ℝ ∞ dp)
    (hdm : ContDiff ℝ ∞ dm) (hS : lift257_C1Small (h257_shift D) rp rm)
    (hd : ∀ p ∈ (h257_shift D).dom, |(dp p).re + (dm p).re| ≤ 1 / 2) :
    MemoirTheorem257H δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_h_of_shift δ h0 hmono hβ hβ' D
    (memoir_theorem_2_57_smallNormalForm δ h0 hmono hβ hβ' hδ hN hdp hdm hS hd)

end Phi

/-! ## Restricting a family of the case `h = 0` to `Z_a(-h)` -/

section Unshift

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {h : ℝ}
variable (S : tr257_Data W) (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) (hερ : ε ≤ h257_ρ h)
  (hεS : h257_εs h ε ≤ S.ε)

include hh hε hερ hεS in
lemma h257_mem_dom_α {p : ℂ × W} (hp : p ∈ tr257_dom ε S.V) : (h257_α h p.1, p.2) ∈ S.dom :=
  ⟨(h257_norm_α_lt hh.le hε hερ hp.1).trans_le hεS, hp.2⟩

include hh hερ in
lemma h257_ok_dom {p : ℂ × W} (hp : p ∈ tr257_dom ε S.V) : h257_Ok h p.1 :=
  h257_ok_of_le hh.le (hp.1.le.trans hερ)

/-- **A family of the case `h = 0` restricted to `Z_a(-h)`**, in the coordinates `σ = s - h`,
`σ' = s' + h`: `b(a, v) = b_S(α_h(a), v)`, `F^±_(a,v)(z) = F^±_{S,(α_h(a), v)}(z ∓ h)`. -/
def h257_unshift : h257_Data W h where
  h_pos := hh
  ε := ε
  ε_pos := hε
  ε_le := hερ
  V := S.V
  isOpen_V := S.isOpen_V
  b p := S.b (h257_α h p.1, p.2)
  b_smooth := S.b_smooth.comp
    (((h257_contDiffOn_α hh.le).comp contDiffOn_fst fun p hp =>
      (show ‖p.1‖ < h257_ρ h from lt_of_lt_of_le hp.1 hερ)).prodMk contDiffOn_snd)
    fun _ hp => h257_mem_dom_α S hh hε hερ hεS hp
  b_zero v hv := by simpa using S.b_zero v hv
  b_lt p hp := S.b_lt _ (h257_mem_dom_α S hh hε hερ hεS hp)
  b_ne p hp ha := S.b_ne _ (h257_mem_dom_α S hh hε hερ hεS hp)
    (h257_α_ne (h257_ok_dom S hh hερ hp) ha)
  Fp p z := S.Fp (h257_α h p.1, p.2) (z - h)
  Fm p z := S.Fm (h257_α h p.1, p.2) (z + h)
  Fp_smooth := by
    have hg : ContDiffOn ℝ ∞ (fun q : (ℂ × W) × ℂ => ((h257_α h q.1.1, q.1.2), q.2 - (h : ℂ)))
        {q | q.1 ∈ tr257_dom ε S.V ∧ q.2 ∈ h257_stripP h q.1.1} :=
      (((h257_contDiffOn_α hh.le).comp (contDiff_fst.comp contDiff_fst).contDiffOn
        fun q hq => (show ‖q.1.1‖ < h257_ρ h from lt_of_lt_of_le hq.1.1 hερ)).prodMk
        (contDiff_snd.comp contDiff_fst).contDiffOn).prodMk
        (contDiff_snd.sub contDiff_const).contDiffOn
    exact S.Fp_smooth.comp hg fun q hq => ⟨h257_mem_dom_α S hh hε hερ hεS hq.1,
      h257_mem_stripP_α hh.le (h257_ok_dom S hh hερ hq.1) hq.2⟩
  Fm_smooth := by
    have hg : ContDiffOn ℝ ∞ (fun q : (ℂ × W) × ℂ => ((h257_α h q.1.1, q.1.2), q.2 + (h : ℂ)))
        {q | q.1 ∈ tr257_dom ε S.V ∧ q.2 ∈ h257_stripM h q.1.1} :=
      (((h257_contDiffOn_α hh.le).comp (contDiff_fst.comp contDiff_fst).contDiffOn
        fun q hq => (show ‖q.1.1‖ < h257_ρ h from lt_of_lt_of_le hq.1.1 hερ)).prodMk
        (contDiff_snd.comp contDiff_fst).contDiffOn).prodMk
        (contDiff_snd.add contDiff_const).contDiffOn
    exact S.Fm_smooth.comp hg fun q hq => ⟨h257_mem_dom_α S hh hε hερ hεS hq.1,
      h257_mem_stripM_α hh.le (h257_ok_dom S hh hερ hq.1) hq.2⟩
  Fp_holo p hp := (S.Fp_holo _ (h257_mem_dom_α S hh hε hερ hεS hp)).comp
    (differentiable_id.sub_const _).differentiableOn fun _ hz =>
      h257_mem_stripP_α hh.le (h257_ok_dom S hh hερ hp) hz
  Fm_holo p hp := (S.Fm_holo _ (h257_mem_dom_α S hh hε hερ hεS hp)).comp
    (differentiable_id.add_const _).differentiableOn fun _ hz =>
      h257_mem_stripM_α hh.le (h257_ok_dom S hh hερ hp) hz
  Fp_per p z := by
    rw [show z + Complex.I - h = (z - h) + Complex.I by ring, S.Fp_per]
  Fm_per p z := by
    rw [show z + Complex.I + h = (z + h) + Complex.I by ring, S.Fm_per]
  Fp_inj p hp z hz w hw hk := by
    have hok := h257_ok_dom S hh hερ hp
    obtain ⟨k, hk⟩ := S.Fp_inj _ (h257_mem_dom_α S hh hε hερ hεS hp) _
      (h257_mem_stripP_α hh.le hok hz) _ (h257_mem_stripP_α hh.le hok hw) hk
    exact ⟨k, by linear_combination hk⟩
  Fm_inj p hp z hz w hw hk := by
    have hok := h257_ok_dom S hh hερ hp
    obtain ⟨k, hk⟩ := S.Fm_inj _ (h257_mem_dom_α S hh hε hερ hεS hp) _
      (h257_mem_stripM_α hh.le hok hz) _ (h257_mem_stripM_α hh.le hok hw) hk
    exact ⟨k, by linear_combination hk⟩
  Fp_maps p hp z hz := S.Fp_maps _ (h257_mem_dom_α S hh hε hερ hεS hp) _
    (h257_mem_stripP_α hh.le (h257_ok_dom S hh hερ hp) hz)
  Fm_maps p hp z hz := S.Fm_maps _ (h257_mem_dom_α S hh hε hερ hεS hp) _
    (h257_mem_stripM_α hh.le (h257_ok_dom S hh hερ hp) hz)
  compat p hp ha z hz := by
    have hok := h257_ok_dom S hh hερ hp
    obtain ⟨k, hk⟩ := S.compat _ (h257_mem_dom_α S hh hε hερ hεS hp) (h257_α_ne hok ha) _
      (h257_mem_stripP_α hh.le hok hz)
    refine ⟨k, ?_⟩
    have e : z - (glLength p.1 + glTwist p.1 * Complex.I) + h =
        z - h - (glLength (h257_α h p.1) + glTwist (h257_α h p.1) * Complex.I) := by
      rw [h257_len_α hok ha, h257_twist_α hok]; push_cast; ring
    change S.Fm _ (z - (glLength p.1 + glTwist p.1 * Complex.I) + h) = _
    rw [e]; exact hk
  H := S.H
  H_pos := S.H_pos
  covP p hp w hw hor := by
    have hok := h257_ok_dom S hh hερ hp
    have hor' : (h257_α h p.1, p.2).1 = 0 ∨
        w.re ≤ glLength (S.b (h257_α h p.1, p.2)) - S.H := by
      rcases hor with h0 | h0
      · left; simp [h0]
      · right; exact h0
    obtain ⟨z, hz, k, hk⟩ := S.covP _ (h257_mem_dom_α S hh hε hερ hεS hp) w hw hor'
    refine ⟨z + h, ⟨?_, ?_⟩, k, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re]; linarith [hz.1]
    · by_cases ha : p.1 = 0
      · exact Or.inl ha
      right
      have := hz.2.resolve_left (h257_α_ne hok ha)
      rw [h257_len_α hok ha] at this
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith
    · rw [add_sub_cancel_right]; exact hk
  covM p hp h0 w hw := by
    obtain ⟨z, hz, k, hk⟩ := S.covM _ (h257_mem_dom_α S hh hε hερ hεS hp) (by simp [h0]) w hw
    refine ⟨z - h, ⟨?_, Or.inl h0⟩, k, ?_⟩
    · simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hz.1]
    · rw [sub_add_cancel]; exact hk

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "Ep" => scPair δ h0 hmono

variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

/-- **Theorem 2.57 for the restriction to `Z_a(-h)`**: it follows from Theorem 2.57 for the
family of the case `h = 0`. -/
theorem memoir_theorem_2_57_h_unshift (hT : MemoirTheorem257 δ h0 hmono hβ hβ' S) :
    MemoirTheorem257H δ h0 hmono hβ hβ' (h257_unshift S hh hε hερ hεS) := by
  have hU := isScDomain_famDom (X := Ep) (h257_unshift S hh hε hερ hεS).isOpen_dom
  have hV := isScDomain_famDom (X := Ep) S.isOpen_dom
  have h1 := IsScSmooth.comp hU hV hT (h257_isScSmooth_Γ δ h0 hmono hh.le hερ S.isOpen_V)
    fun q hq => h257_mem_dom_α S hh hε hερ hεS hq
  refine IsScSmooth.congr hU (fun q _ => ?_) h1
  simp only [Function.comp_apply, tr257_Φ, h257_Φ, h257_unshift, h257_Γ, add_sub_cancel_right,
    sub_add_cancel]

end Unshift

/-! ## A family with `h > 0` -/

section Witness

variable {h : ℝ} (hh : 0 < h)

include hh in
lemma h257_εs_le_half : h257_εs h (h257_ρ h) ≤ (em257_shiftData 1 one_pos).ε :=
  (h257_εs_le hh.le (h257_ρ_pos hh.le) le_rfl).trans (by norm_num [em257_shiftData])

/-- **A family on `Z_a(-h)`**: the translation family `em257_shiftData 1` restricted to
`Z_a(-h)`, `|a| < ρ_h`: `b(a) = b₁(α_h(a))`, `φ⁺(z) = z - h + c(α_h(a))`,
`φ⁻(z) = z + h - c(α_h(a))`. -/
def h257_shiftData : h257_Data ℝ h :=
  h257_unshift (em257_shiftData 1 one_pos) hh (h257_ρ_pos hh.le) le_rfl (h257_εs_le_half hh)

/-- **Theorem 2.57 for `h > 0`** holds for `h257_shiftData`, for any two cut-offs. -/
theorem h257_shiftData_theorem :
    MemoirTheorem257H (fun m : ℕ => (m : ℝ) + 1) (by positivity)
      (fun i j h => by simp only; exact_mod_cast Nat.add_lt_add_right h 1)
      isCutoff_stdCutoff cc257_isCutoff_alt (h257_shiftData hh) :=
  memoir_theorem_2_57_h_unshift _ hh _ le_rfl _ _ _ _ isCutoff_stdCutoff cc257_isCutoff_alt
    lift257_shiftData_theorem

end Witness

end GWMemoir.Neck.Trans257
