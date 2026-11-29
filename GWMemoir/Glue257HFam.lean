import GWMemoir.Glue257Germ
import GWMemoir.H257Thm

/-!
# Theorem 2.57 for the family of embeddings of `Z_a(-h)`, all `h ≥ h₀` at once

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(pp. 57–58), data (2): "for sufficiently large `h > 0`, a core-smooth family of holomorphic
embeddings `φ_(a,v) : Z_a(-h) → Z'_b`".

`GWMemoir.Neck.Trans257.h257_Data` is the data for one `h > 0`.  Here one family of embeddings
`φ_(a,v)` of the whole glued cylinders `Z_a` (a `tr257_Data`, the case `h = 0`) and a threshold
`h₀ > 0` are one object (`glue257H_Fam`); for every `h ≥ h₀` its member is the restriction of
`φ_(a,v)` to `Z_a(-h)` (`glue257H_Fam.mem`, built with `h257_unshift`), on the parameter disc
`|a| < ε_h` of radius `glue257H_ε` (so that `a ↦ a' = α_h(a)` is smooth and stays in the disc of
the family).  The map `Φ` of every member is the map `Φ` of the family composed with
`(a, v, ξ) ↦ (α_h(a), v, ξ)` (`glue257H_Φ_eq`).

## Main results

* `glue257H_Fam`, `glue257H_Fam.mem`: the family and its members.
* `glue257H_theorem_of_germ`: sc-smoothness of `Φ` of the family on `O ⊕ E'` for an open
  `O ⊇ {0} × V` gives, for every `h ≥ h₀`, sc-smoothness of `Φ` of the member on `O_h ⊕ E'` for an
  open `O_h ⊇ {0} × V`.
* **`memoir_theorem_2_57_family_det`**: under `glue257_DetGerm` for the family, Theorem 2.57 near
  `{0} × V` holds for every member, `h ≥ h₀`.
* `glue257H_theorem_of_full`: Theorem 2.57 for the family gives Theorem 2.57 for every member.
* `glue257H_sinFam`, `glue257H_sinFam_theorem`: the family `germ257_sinData` with `h₀ = 1`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. The radius of the parameter disc -/

section Radius

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- `ε_h = 1 / log(e^{1/ε} + e³ + 2h)`, for the disc `|a| < ε` of the family. -/
def glue257H_ε (S : tr257_Data W) (h : ℝ) : ℝ :=
  (Real.log (Real.exp S.ε⁻¹ + Real.exp 3 + 2 * h))⁻¹

variable (S : tr257_Data W) {h : ℝ}

lemma glue257H_log_pos (hh : 0 ≤ h) : 0 < Real.log (Real.exp S.ε⁻¹ + Real.exp 3 + 2 * h) := by
  refine Real.log_pos ?_
  have := Real.exp_pos S.ε⁻¹
  have : 1 < Real.exp 3 := Real.one_lt_exp_iff.2 (by norm_num)
  linarith

lemma glue257H_ε_pos (hh : 0 ≤ h) : 0 < glue257H_ε S h :=
  inv_pos.2 (glue257H_log_pos S hh)

lemma glue257H_ε_le (hh : 0 ≤ h) : glue257H_ε S h ≤ h257_ρ h := by
  have h3 : 1 < Real.exp 3 := Real.one_lt_exp_iff.2 (by norm_num)
  have hl : 0 < Real.log (Real.exp 3 + 2 * h) := Real.log_pos (by linarith)
  unfold glue257H_ε h257_ρ
  refine inv_anti₀ hl (Real.log_le_log (by linarith) ?_)
  linarith [Real.exp_pos S.ε⁻¹]

lemma glue257H_εs_le (hh : 0 < h) : h257_εs h (glue257H_ε S h) ≤ S.ε := by
  have hε := glue257H_ε_pos S hh.le
  have hερ := glue257H_ε_le S hh.le
  have e := h257_exp_εs hh.le hε hερ
  have hp := h257_εs_pos hh.le hε hερ
  have hL : 0 < Real.exp S.ε⁻¹ + Real.exp 3 + 2 * h := by
    have := Real.exp_pos S.ε⁻¹; have := Real.exp_pos 3; linarith
  have e2 : Real.exp (glue257H_ε S h)⁻¹ = Real.exp S.ε⁻¹ + Real.exp 3 + 2 * h := by
    rw [glue257H_ε, inv_inv, Real.exp_log hL]
  rw [e2] at e
  have h1 : Real.exp S.ε⁻¹ ≤ Real.exp (h257_εs h (glue257H_ε S h))⁻¹ := by
    rw [e]; linarith [Real.exp_pos 3]
  rw [Real.exp_le_exp] at h1
  exact (inv_le_inv₀ S.ε_pos hp).1 h1

end Radius

/-! ## 2. The family and its members -/

section Fam

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **One family for all `h ≥ h₀`** (Memoir p. 57, data (2)): a family `φ_(a,v)` of embeddings
of the glued cylinders `Z_a` (data (1)–(3) for `h = 0`) and a threshold `h₀ > 0`; for `h ≥ h₀`
the embeddings of `Z_a(-h)` are the restrictions of `φ_(a,v)`. -/
structure glue257H_Fam (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] where
  /-- the family of embeddings of `Z_a`. -/
  S : tr257_Data W
  /-- the threshold for `h`. -/
  h₀ : ℝ
  h₀_pos : 0 < h₀

namespace glue257H_Fam

variable (F : glue257H_Fam W) {h : ℝ}

lemma pos (hh : F.h₀ ≤ h) : 0 < h := F.h₀_pos.trans_le hh

/-- **The member for `h ≥ h₀`**: `φ_(a,v)` restricted to `Z_a(-h)`, in the coordinates
`σ = s - h`, `σ' = s' + h`, on `|a| < ε_h` (`h257_unshift`). -/
def mem (hh : F.h₀ ≤ h) : h257_Data W h :=
  h257_unshift F.S (F.pos hh) (glue257H_ε_pos F.S (F.pos hh).le)
    (glue257H_ε_le F.S (F.pos hh).le) (glue257H_εs_le F.S (F.pos hh))

lemma mem_V (hh : F.h₀ ≤ h) : (F.mem hh).V = F.S.V := rfl

lemma mem_ε (hh : F.h₀ ≤ h) : (F.mem hh).ε = glue257H_ε F.S h := rfl

lemma mem_Fp (hh : F.h₀ ≤ h) (p : ℂ × W) (z : ℂ) :
    (F.mem hh).Fp p z = F.S.Fp (h257_α h p.1, p.2) (z - h) := rfl

lemma mem_Fm (hh : F.h₀ ≤ h) (p : ℂ × W) (z : ℂ) :
    (F.mem hh).Fm p z = F.S.Fm (h257_α h p.1, p.2) (z + h) := rfl

lemma mem_b (hh : F.h₀ ≤ h) (p : ℂ × W) : (F.mem hh).b p = F.S.b (h257_α h p.1, p.2) := rfl

end glue257H_Fam

end Fam

/-! ## 3. Theorem 2.57 for the members -/

section Thm

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

variable (F : glue257H_Fam W) {h : ℝ} (hh : F.h₀ ≤ h)

/-- **`Φ` of a member is `Φ` of the family after `a ↦ α_h(a)`.** -/
lemma glue257H_Φ_eq (q : ((ScBanach.const (ℂ × W)).prod Ep) 0) :
    h257_Φ δ h0 hmono hβ hβ' (F.mem hh) q =
      tr257_Φ δ h0 hmono hβ hβ' F.S (h257_Γ δ h0 hmono h q) := by
  simp only [tr257_Φ, h257_Φ, glue257H_Fam.mem, h257_unshift, h257_Γ, add_sub_cancel_right,
    sub_add_cancel]

/-- **From the family to the members, near `{0} × V`**: if `Φ` of the family is sc-smooth on
`O ⊕ E'` for an open `O` with `{0} × V ⊆ O`, then for every `h ≥ h₀` the map `Φ` of the member is
sc-smooth on `O_h ⊕ E'` for an open `O_h` with `{0} × V ⊆ O_h ⊆ D_{ε_h} × V`. -/
theorem glue257H_theorem_of_germ {O : Set (ℂ × W)} (hO : IsOpen O)
    (hO0 : ∀ v ∈ F.S.V, ((0 : ℂ), v) ∈ O)
    (hT : IsScSmooth (famDom Ep O) (tr257_Φ δ h0 hmono hβ hβ' F.S)) :
    ∃ O' : Set (ℂ × W), IsOpen O' ∧ O' ⊆ (F.mem hh).dom ∧
      (∀ v ∈ (F.mem hh).V, ((0 : ℂ), v) ∈ O') ∧
      IsScSmooth (famDom Ep O') (h257_Φ δ h0 hmono hβ hβ' (F.mem hh)) := by
  have hpos := F.pos hh
  have hερ := glue257H_ε_le F.S hpos.le
  set g : ℂ × W → ℂ × W := fun p => (h257_α h p.1, p.2) with hg
  have hgc : ContinuousOn g (F.mem hh).dom :=
    (((h257_contDiffOn_α hpos.le).comp contDiffOn_fst fun p hp =>
      (show ‖p.1‖ < h257_ρ h from lt_of_lt_of_le hp.1 hερ)).prodMk contDiffOn_snd).continuousOn
  set O' := (F.mem hh).dom ∩ g ⁻¹' O with hO'
  have hO'o : IsOpen O' := hgc.isOpen_inter_preimage (F.mem hh).isOpen_dom hO
  refine ⟨O', hO'o, inter_subset_left, fun v hv => ⟨⟨?_, hv⟩, ?_⟩, ?_⟩
  · rw [norm_zero]; exact glue257H_ε_pos F.S hpos.le
  · change (h257_α h 0, v) ∈ O
    rw [h257_α_zero]; exact hO0 v hv
  have hU := isScDomain_famDom (X := Ep) hO'o
  have hV := isScDomain_famDom (X := Ep) hO
  have hΓ := (h257_isScSmooth_Γ δ h0 hmono hpos.le hερ F.S.isOpen_V).of_subset hU
    fun q hq => hq.1
  have h1 := IsScSmooth.comp hU hV hT hΓ fun q hq => hq.2
  refine IsScSmooth.congr hU (fun q _ => ?_) h1
  rw [Function.comp_apply, glue257H_Φ_eq]

/-- **Theorem 2.57 for the family gives Theorem 2.57 for every member.** -/
theorem glue257H_theorem_of_full (hT : MemoirTheorem257 δ h0 hmono hβ hβ' F.S) :
    MemoirTheorem257H δ h0 hmono hβ hβ' (F.mem hh) :=
  memoir_theorem_2_57_h_unshift F.S (F.pos hh) _ _ _ δ h0 hmono hβ hβ' hT

/-- **Theorem 2.57 for every member, `h ≥ h₀`** (HWZ, *Applications of Polyfold Theory I*,
Theorem 2.57, data (2) "for sufficiently large `h`"): under `glue257_DetGerm` for the family
(the normal form near each `(0, v₀)` with `det Dφ̃^± ≠ 0` on the closed half-planes), for every
`h ≥ h₀` the map `Φ` of the member is sc-smooth on `O_h ⊕ E'` for an open `O_h` with
`{0} × V ⊆ O_h ⊆ D_{ε_h} × V`. -/
theorem memoir_theorem_2_57_family_det (hδ : 0 < δ 0) (hG : glue257_DetGerm F.S) :
    ∃ O' : Set (ℂ × W), IsOpen O' ∧ O' ⊆ (F.mem hh).dom ∧
      (∀ v ∈ (F.mem hh).V, ((0 : ℂ), v) ∈ O') ∧
      IsScSmooth (famDom Ep O') (h257_Φ δ h0 hmono hβ hβ' (F.mem hh)) := by
  obtain ⟨O, hO, -, hO0, hT⟩ := memoir_theorem_2_57_germ_det δ h0 hmono hβ hβ' hδ hG
  exact glue257H_theorem_of_germ δ h0 hmono hβ hβ' F hh hO hO0 hT

end Thm

/-! ## 4. A family with the hypothesis -/

section Wit

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- The family `germ257_sinData` with the threshold `h₀ = 1`. -/
def glue257H_sinFam : glue257H_Fam ℝ := ⟨germ257_sinData, 1, one_pos⟩

/-- **Theorem 2.57 for every member of `glue257H_sinFam`**, `h ≥ 1`. -/
theorem glue257H_sinFam_theorem (hδ : 0 < δ 0) {h : ℝ} (hh : glue257H_sinFam.h₀ ≤ h) :
    ∃ O' : Set (ℂ × ℝ), IsOpen O' ∧ O' ⊆ (glue257H_sinFam.mem hh).dom ∧
      (∀ v ∈ (glue257H_sinFam.mem hh).V, ((0 : ℂ), v) ∈ O') ∧
      IsScSmooth (famDom Ep O') (h257_Φ δ h0 hmono hβ hβ' (glue257H_sinFam.mem hh)) :=
  memoir_theorem_2_57_family_det δ h0 hmono hβ hβ' glue257H_sinFam hh hδ glue257_sinData_detGerm

end Wit

end GWMemoir.Neck.Trans257
