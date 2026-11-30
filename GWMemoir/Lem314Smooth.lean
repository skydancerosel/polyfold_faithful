import GWMemoir.Cor255NNode
import GWMemoir.CutoffChange257
import GWMemoir.H257Thm
import GWMemoir.Lem314Sec

/-!
# Lemmas 3.16 and 3.17 at the nodal constant map: the sc-smoothness near the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, proof of
Theorem 3.13, Lemmas 3.16, 3.17 (pp. 71–73), and Theorem 2.57 (p. 58).

For the two good families of the small disk structures `D` and `D' = D.shrink h` at the nodal
constant map (`GWMemoir.Lem314Iso`, `GWMemoir.Lem314Sec`), the memoir's last case of the proof
of Lemma 3.17 ("a nodal point ... a direct application of Theorem 2.57") reads as follows.
Near the node, `η'` is determined on the neck of `S'_{a'}` by
`⊕'_{a'}(η') = ⊕_a(η) ∘ φ_a⁻¹`, `⊖'_{a'}(η') = 0`, where `φ_a⁻¹ : Z'_{a'} → Z_a` is
`[s', t] ↦ [s' + h, t]` and `a = A_h(a')` (the inverse of `α_h`).  This is the equation of
Theorem 2.57 for the data `lem314_data`:

* parameter `a'` with `|a'| < ε'`, `ε' = |α_h(ε₀)|`, `ε₀ ≤ ρ_h`; no `v` (`W = Unit`);
* `b(a') = A_h(a')`, so `R(b(a')) = R(a') + 2h` with the same twist;
* `φ⁺(z) = z + h`, `φ⁻(z') = z' - h` in the `+` and `-` coordinates (`lem314_cylMap`: on the
  cylinder this is `φ_a⁻¹`), `H = h + 1`.

## Main results

* `lem314_data`, `lem314_transRot`: the data are of translation form.
* `lem314_detGerm_of_transRot`: every translation-rotation family satisfies `glue257_DetGerm`
  (normal form with `r^± = 0` for every window `Δ > 1`, derivative the identity).
* **`memoir_lemma_3_17_node_shrink_sc`**:
  1. Lemma 3.16: `(a, ξ) ↦ (α_h(a), ξ)` is sc-smooth on `{|a| < ε₀} ⊕ E`;
  2. near the node, through the corollary `memoir_corollary_2_55_noded_det`: the transition map
     `Φ(a', ξ) = η'` is sc-smooth on `O ⊕ E` for an open `O ∋ 0`, for `h = 0` and for every
     member on `Z_{a'}(-h₁)`, `h₁ ≥ 1`, and `Φ(a', ξ)` is the solution of the equations;
  3. Theorem 2.57 for the data on the whole parameter disc (translation case);
  4. `q = (a, ξ) ↦ η'(q) = Φ(α_h(a), ξ)` is sc-smooth on `{|a| < ε₀} ⊕ E`.
* `lem314_b_ne`: for `h > 0` the gluing parameter transformation `A_h` is not the identity.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. Translation-rotation families satisfy `glue257_DetGerm` -/

section Det

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {c θp θm : ℂ × W → ℝ}

/-- Translation-rotation families are in normal form with `r^± = 0`, for every window `Δ > 1`. -/
theorem lem314_nf (hT : tr257_IsTransRot D c θp θm) {Δ : ℝ} (hΔ : 1 < Δ) :
    em257_NormalForm D Δ (fun p => c p + θp p * Complex.I) (fun p => -c p + θm p * Complex.I)
      (fun _ _ => 0) (fun _ _ => 0) where
  one_lt_Δ := hΔ
  dp_smooth := (Complex.ofRealCLM.contDiff.comp_contDiffOn hT.c_smooth).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hT.θp_smooth).mul contDiffOn_const)
  dm_smooth := (Complex.ofRealCLM.contDiff.comp_contDiffOn hT.c_smooth).neg.add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hT.θm_smooth).mul contDiffOn_const)
  rp_smooth := contDiff_const
  rm_smooth := contDiff_const
  rp_per _ _ := rfl
  rm_per _ _ := rfl
  rp_decay := em257_decay_zero _ _ _
  rm_decay := em257_decay_zero _ _ _
  extP_maps p hp z hz := by
    simp only [em257_halfP, mem_ofPred_eq] at hz ⊢
    simp; linarith [hT.c_nonneg p hp]
  extM_maps p hp z hz := by
    simp only [em257_halfM, mem_ofPred_eq] at hz ⊢
    simp; linarith [hT.c_nonneg p hp]
  extP_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  extM_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  Fp_eq p hp z _ := by rw [hT.Fp_eq p hp z, add_zero]
  Fm_eq p hp z _ := by rw [hT.Fm_eq p hp z, add_zero]

lemma lem314_det_transl (d : ℂ) (x : ℝ × ℝ) :
    (fderiv ℝ (fun y => pull257_vec ((fun u => u + d) (lift257_toC y))) x).det ≠ 0 :=
  glw257_det_holo ((hasDerivAt_id _).add_const _) one_ne_zero

/-- **Translation-rotation families satisfy `glue257_DetGerm`.** -/
theorem lem314_detGerm_of_transRot (hT : tr257_IsTransRot D c θp θm) : glue257_DetGerm D := by
  intro v₀ hv₀ Δ hΔ
  refine ⟨⟨D.ε, D.V, D.ε_pos, le_rfl, D.isOpen_V, subset_rfl⟩, hv₀, _, _, fun _ _ => 0,
    fun _ _ => 0, germ257_nf_mono (germ257_sub_restrict D _) (lem314_nf hT hΔ),
    fun x _ => ?_, fun x _ => ?_⟩
  · have e : (fun y => lift257_Ψ (fun p => (c p : ℂ) + θp p * Complex.I) (fun _ _ => 0)
        (((0 : ℂ), v₀), y)) = fun y => pull257_vec ((fun u => u +
          ((c ((0 : ℂ), v₀) : ℂ) + θp ((0 : ℂ), v₀) * Complex.I)) (lift257_toC y)) := by
      funext y; rw [lift257_Ψ_eq, add_zero]
    rw [e]
    exact lem314_det_transl _ x
  · have e : (fun y => lift257_Ψ (fun p => -(c p : ℂ) + θm p * Complex.I) (fun _ _ => 0)
        (((0 : ℂ), v₀), y)) = fun y => pull257_vec ((fun u => u +
          (-(c ((0 : ℂ), v₀) : ℂ) + θm ((0 : ℂ), v₀) * Complex.I)) (lift257_toC y)) := by
      funext y; rw [lift257_Ψ_eq, add_zero]
    rw [e]
    exact lem314_det_transl _ x

end Det

/-! ## 2. The data of the transition near the node -/

section Data

variable {h : ℝ} (hh : 0 ≤ h) {ε₀ : ℝ} (hε : 0 < ε₀) (hερ : ε₀ ≤ h257_ρ h)

include hh in
lemma lem314_stripP_maps {a : ℂ} {z : ℂ} (hz : z ∈ tr257_stripP a) :
    z + h ∈ tr257_stripP (h257_A h a) := by
  refine ⟨by simp; linarith [hz.1], ?_⟩
  by_cases ha : a = 0
  · left; simp [ha]
  · right
    rcases hz.2 with h0 | hlt
    · exact absurd h0 ha
    · rw [h257_len_A hh ha]; simp; linarith

include hh in
lemma lem314_stripM_maps {a : ℂ} {z : ℂ} (hz : z ∈ tr257_stripM a) :
    z - h ∈ tr257_stripM (h257_A h a) := by
  refine ⟨by simp; linarith [hz.1], ?_⟩
  by_cases ha : a = 0
  · left; simp [ha]
  · right
    rcases hz.2 with h0 | hlt
    · exact absurd h0 ha
    · rw [h257_len_A hh ha]; simp; linarith

/-- **The data of Theorem 2.57 for the transition near the node**: parameter `a'`,
`b(a') = A_h(a')`, `φ⁺ = z + h`, `φ⁻ = z' - h`, `H = h + 1`. -/
def lem314_data : tr257_Data Unit where
  ε := h257_εs h ε₀
  ε_pos := h257_εs_pos hh hε hερ
  ε_le := (h257_εs_le hh hε hερ).trans (by norm_num)
  V := univ
  isOpen_V := isOpen_univ
  b p := h257_A h p.1
  b_smooth := ((h257_contDiff_A hh).comp contDiff_fst).contDiffOn
  b_zero _ _ := h257_A_zero
  b_lt p hp := by
    have h1 := h257_norm_A_lt hh hε hερ hp.1
    have h2 := h257_ρ_le hh
    linarith
  b_ne p _ hp := h257_A_ne hh hp
  Fp _ z := z + h
  Fm _ z := z - h
  Fp_smooth := (contDiff_snd.add contDiff_const).contDiffOn
  Fm_smooth := (contDiff_snd.sub contDiff_const).contDiffOn
  Fp_holo _ _ := (differentiable_id.add_const _).differentiableOn
  Fm_holo _ _ := (differentiable_id.sub_const _).differentiableOn
  Fp_per _ _ := by ring
  Fm_per _ _ := by ring
  Fp_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  Fm_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  Fp_maps _ _ _ hz := lem314_stripP_maps hh hz
  Fm_maps _ _ _ hz := lem314_stripM_maps hh hz
  compat p _ ha z _ := ⟨0, by rw [h257_len_A hh ha, h257_twist_A hh]; push_cast; ring⟩
  H := h + 1
  H_pos := by linarith
  covP p _ w hw hw' := by
    refine ⟨w - h, ⟨by simp; linarith, ?_⟩, 0, by simp⟩
    by_cases ha : p.1 = 0
    · exact Or.inl ha
    · right
      rcases hw' with h0 | hle
      · exact absurd h0 ha
      · rw [h257_len_A hh ha] at hle; simp; linarith
  covM p _ h0 w hw := ⟨w + h, ⟨by simp; linarith, Or.inl h0⟩, 0, by simp⟩

lemma lem314_data_Fp (p : ℂ × Unit) (z : ℂ) : (lem314_data hh hε hερ).Fp p z = z + h := rfl

lemma lem314_data_b (p : ℂ × Unit) : (lem314_data hh hε hερ).b p = h257_A h p.1 := rfl

/-- On the cylinder, `φ⁺` is `[s', t] ↦ [s' + h, t]` (`t` taken in `(0, 1]`), the map `φ_a⁻¹`
of `lem314_θ` on `Z'_{a'}`. -/
lemma lem314_cylMap (p : ℂ × Unit) (x : ℝ × ℝ) :
    tr257_cylMap ((lem314_data hh hε hερ).Fp p) x = (x.1 + h, rot 0 x.2) := by
  simp [tr257_cylMap, lem314_data]

/-- The data are of translation form, `c = h`, `θ^± = 0`. -/
theorem lem314_transRot :
    tr257_IsTransRot (lem314_data hh hε hερ) (fun _ => h) (fun _ => 0) (fun _ => 0) where
  c_smooth := contDiffOn_const
  θp_smooth := contDiffOn_const
  θm_smooth := contDiffOn_const
  c_nonneg _ _ := hh
  Fp_eq _ _ z := by simp [lem314_data]
  Fm_eq _ _ z := by simp [lem314_data]; ring

/-- **The gluing parameter transformation is not the identity** for `h > 0`:
`R(A_h(a')) = R(a') + 2h`. -/
theorem lem314_b_ne (hh0 : 0 < h) (p : ℂ × Unit) (ha : p.1 ≠ 0) :
    (lem314_data hh0.le hε hερ).b p ≠ p.1 := by
  intro e
  have := h257_len_A hh0.le ha
  rw [lem314_data_b] at e
  rw [e] at this
  linarith

end Data

/-! ## 3. Lemmas 3.16 and 3.17 near the node -/

section Main

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')
variable {h : ℝ} (hh : 0 ≤ h) {ε₀ : ℝ} (hε : 0 < ε₀) (hερ : ε₀ ≤ h257_ρ h)

local notation "Ep" => scPair δ h0 hmono

/-- The data as a family for all `h₁ ≥ 1` (`glue257H_Fam`). -/
def lem314_fam : glue257H_Fam Unit := ⟨lem314_data hh hε hερ, 1, one_pos⟩

/-- **Lemmas 3.16 and 3.17 at the nodal constant map, near the node** (HWZ, *Applications of
Polyfold Theory I*, pp. 71–73), for the good families of the disk structures `D` and
`D.shrink h` (the transition near the node is the data `lem314_data`, `a = A_h(a')`), with
`0 < δ₀`, any two cut-offs and `0 < ε₀ ≤ ρ_h`:

1. (Lemma 3.16) `(a, ξ) ↦ (α_h(a), ξ)` is sc-smooth on `{|a| < ε₀} ⊕ E`;
2. (Lemma 3.17 at the nodal point, through `memoir_corollary_2_55_noded_det`) the transition
   map `Φ(a', ξ) = η'` is sc-smooth on `O ⊕ E` for an open `O ∋ (0, ())`, and so is the map of
   every member on `Z_{a'}(-h₁)`, `h₁ ≥ 1`; `Φ(a', ξ)` is the solution of
   `⊕_{a'}(η') = ⊕'_{A_h(a')}(ξ) ∘ φ_{a'}`, `⊖_{a'}(η') = 0` whenever there is one;
3. (Theorem 2.57, translation case) `Φ` is sc-smooth on `{|a'| < ε'} ⊕ E`;
4. (Lemma 3.17) `q = (a, ξ) ↦ η'(q) = Φ(α_h(a), ξ)` is sc-smooth on `{|a| < ε₀} ⊕ E`. -/
theorem memoir_lemma_3_17_node_shrink_sc (hδ : 0 < δ 0) :
    IsScSmooth (famDom Ep (tr257_dom ε₀ (univ : Set Unit))) (h257_Γ δ h0 hmono h) ∧
    ((∃ O : Set (ℂ × Unit), IsOpen O ∧ O ⊆ (lem314_data hh hε hερ).dom ∧
      (∀ v ∈ (lem314_data hh hε hερ).V, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (tr257_Φ δ h0 hmono hβ hβ' (lem314_data hh hε hερ))) ∧
    (∀ {h₁ : ℝ} (hh₁ : (lem314_fam hh hε hερ).h₀ ≤ h₁), ∃ O' : Set (ℂ × Unit), IsOpen O' ∧
      O' ⊆ ((lem314_fam hh hε hερ).mem hh₁).dom ∧
      (∀ v ∈ ((lem314_fam hh hε hερ).mem hh₁).V, ((0 : ℂ), v) ∈ O') ∧
      IsScSmooth (famDom Ep O') (h257_Φ δ h0 hmono hβ hβ' ((lem314_fam hh hε hερ).mem hh₁))) ∧
    (∀ (q : ((ScBanach.const (ℂ × Unit)).prod Ep) 0) (η : Ep 0),
      tr257_Solves δ h0 hmono hβ hβ' q.1.1 ((lem314_data hh hε hερ).b q.1)
        (tr257_cylMap ((lem314_data hh hε hερ).Fp q.1))
        (tr257_cylMap ((lem314_data hh hε hερ).Fm q.1)) q.2 η →
      tr257_Φ δ h0 hmono hβ hβ' (lem314_data hh hε hερ) q = η)) ∧
    MemoirTheorem257 δ h0 hmono hβ hβ' (lem314_data hh hε hερ) ∧
    IsScSmooth (famDom Ep (tr257_dom ε₀ (univ : Set Unit)))
      (tr257_Φ δ h0 hmono hβ hβ' (lem314_data hh hε hερ) ∘ h257_Γ δ h0 hmono h) := by
  have hΓ := h257_isScSmooth_Γ δ h0 hmono (W := Unit) hh hερ isOpen_univ
  have hT := memoir_theorem_2_57_transRot_two_cutoffs δ h0 hmono hβ hβ' hδ
    (lem314_transRot hh hε hερ)
  refine ⟨hΓ, memoir_corollary_2_55_noded_det δ h0 hmono hβ hβ' hδ (lem314_fam hh hε hερ)
    (lem314_detGerm_of_transRot (lem314_transRot hh hε hερ)), hT, ?_⟩
  exact IsScSmooth.comp (isScDomain_famDom (X := Ep) (h257_isOpen_dom isOpen_univ))
    (isScDomain_famDom (X := Ep) (lem314_data hh hε hερ).isOpen_dom) hT hΓ
    fun q hq => ⟨h257_norm_α_lt hh hε hερ hq.1, mem_univ _⟩

end Main

end GWMemoir.Neck.Trans257
