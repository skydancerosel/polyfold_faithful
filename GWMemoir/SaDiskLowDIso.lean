import GWMemoir.SaDiskLowDDisks
import GWMemoir.Lem314Iso

/-!
# Lemma 3.14 at the nodal constant map, for unequal shifts at the two nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, proof of
Theorem 3.13, Lemma 3.14 (pp. 70–71).

As in `GWMemoir.Lem314Iso`, `Σ' = Θ = ∅` and there is no `v`.  The two good families differ in
the small disk structure: `D` and `D'' = D.shrinkXY h_x h_y` (`GWMemoir.SaDiskLowDDisks`), with
`h_x, h_y ≥ 0` possibly different.  The germ of Lemma 3.14 is explicit:

* the gluing parameter transformation is `a'' = α_h(a)`, `h = (h_x + h_y)/2` (`sdgκ h_x h_y`), with
  `R(a'') = R(a) - h_x - h_y` and the same twist; it is the one of `D.shrink h`
  (`memoir_lemma_3_14_node_shrink`);
* `φ_a : S_a → S''_{a''}` is the identity on the core of `D`, sends the points `[s, t]` of `Z_a`
  with `s < h_x` (resp. `s > R - h_y`) to `σ_x(s, t)` (resp. `σ_y(s - R, t - ϑ)`) in the core of
  `D''`, and the other points to `[s - h_x, t] ∈ Z''_{a''}` (`sdlD_φ`).  Its inverse
  `sdlD_θ` is `[s'', t] ↦ [s'' + h_x, t]` on `Z''_{a''}`: the reading `s ↦ s + h_x` of the
  glued parts in `GWMemoir.SaDiskLowSec` (`sdl_tr_glue`).

For `h_x = h_y = h` the maps are those of `GWMemoir.Lem314Iso` (`sdlD_φ_self`).

* **`memoir_lemma_3_14_node_shrinkXY`**: Lemma 3.14 for the pair `D`, `D''`.
* **`memoir_lemma_3_14_node_shrinkXY_quarter_half`**: the witness at `h_x = 1/4`,
  `h_y = 1/2`, with `D''` not an equal shrinking of `D`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

variable {hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy) (D : nodeU_Disks)

local notation "D''" => D.shrinkXY hx0 hy0

/-! ## 1. The points of the core of `D''` which are not in the core of `D` -/

section Collars

variable {hx0 hy0 D}

lemma sdlD_σx_lt {c : nodeU_Core (D'')} {p : HalfP} (hp : D.σx p = c.1) : p.1.1 < hx := by
  by_contra hlt
  push Not at hlt
  apply c.2.1
  refine Or.inr ⟨(⟨p.1.1 - hx, mem_Ici.2 (by linarith)⟩, p.2), ?_⟩
  rw [nodeU_Disks.shrinkXY_σx, ← hp]
  congr 1
  refine Prod.ext (Subtype.ext ?_) rfl
  simp [lem314_shP]

lemma sdlD_σy_gt {c : nodeU_Core (D'')} {p : HalfN} (hp : D.σy p = c.1) : -hy < p.1.1 := by
  by_contra hlt
  push Not at hlt
  apply c.2.2
  refine Or.inr ⟨(⟨p.1.1 + hy, mem_Iic.2 (by linarith)⟩, p.2), ?_⟩
  rw [nodeU_Disks.shrinkXY_σy, ← hp]
  congr 1
  refine Prod.ext (Subtype.ext ?_) rfl
  simp [lem314_shN]

lemma sdlD_cases {c : nodeU_Core (D'')} (hc : ¬ (c.1 ∉ D.Dx ∧ c.1 ∉ D.Dy)) :
    (∃ p, D.σx p = c.1) ∨ ∃ p, D.σy p = c.1 := by
  rcases D.cases c.1 with h1 | h1 | h1 | h1 | h1
  · exact absurd h1 hc
  · exact absurd (Or.inl h1) c.2.1
  · exact absurd (Or.inl h1) c.2.2
  · exact Or.inl h1
  · exact Or.inr h1

end Collars

/-! ## 2. The maps -/

section Maps

variable {R R' : ℝ} (hR : R = R' + hx + hy) (hR' : 0 ≤ R') (ϑ : ℝ)

include hx0 hy0 hR hR' in
lemma sdlD_R_nonneg : 0 ≤ R := by linarith

include hR in
open Classical in
/-- **`φ_a : S_a → S''_{a''}`** (`R = R(a)`, `R' = R(a'')`, `ϑ` the twist). -/
def sdlD_φ : nodeU_Sa D R → nodeU_Sa (D'') R'
  | Sum.inl c => Sum.inl ⟨c.1, sdlD_core_mono D hx0 hy0 c.2⟩
  | Sum.inr y =>
    if h1 : y.1.1 < hx then
      Sum.inl ⟨D.σx (⟨y.1.1, mem_Ici.2 y.1.2.1⟩, y.2), sdlD_σx_core D hx0 hy0 h1⟩
    else if h2 : R' + hx < y.1.1 then
      Sum.inl ⟨D.σy (⟨y.1.1 - R, mem_Iic.2 (by linarith [y.1.2.2])⟩, y.2 - (ϑ : S1)),
        sdlD_σy_core D hx0 hy0 (show -hy < y.1.1 - R by linarith)⟩
    else Sum.inr (⟨y.1.1 - hx, by push Not at h1; linarith, by push Not at h2; linarith⟩, y.2)

include hR hR' in
open Classical in
/-- **`θ = φ_a⁻¹ : S''_{a''} → S_a`**. -/
def sdlD_θ : nodeU_Sa (D'') R' → nodeU_Sa D R
  | Sum.inr y => Sum.inr (⟨y.1.1 + hx, by linarith [y.1.2.1], by linarith [y.1.2.2]⟩, y.2)
  | Sum.inl c =>
    if hc : c.1 ∉ D.Dx ∧ c.1 ∉ D.Dy then Sum.inl ⟨c.1, hc⟩
    else if hxp : ∃ p, D.σx p = c.1 then
      Sum.inr (⟨hxp.choose.1.1, hxp.choose.1.2,
        by linarith [sdlD_σx_lt hxp.choose_spec]⟩, hxp.choose.2)
    else if hyp : ∃ p, D.σy p = c.1 then
      Sum.inr (⟨hyp.choose.1.1 + R, by linarith [sdlD_σy_gt hyp.choose_spec],
        by linarith [mem_Iic.1 hyp.choose.1.2]⟩, hyp.choose.2 + (ϑ : S1))
    else Sum.inr (⟨0, le_rfl, sdlD_R_nonneg hx0 hy0 hR hR'⟩, 0)

lemma sdlD_θ_core (c : nodeU_Core D) :
    sdlD_θ hx0 hy0 D hR hR' ϑ (Sum.inl ⟨c.1, sdlD_core_mono D hx0 hy0 c.2⟩) = Sum.inl c := by
  simp only [sdlD_θ, dif_pos c.2]
  rfl

/-- On `Z''_{a''}`, `θ[s'', t] = [s'' + h_x, t]`. -/
lemma sdlD_θ_cyl (y : Zcyl R') :
    sdlD_θ hx0 hy0 D hR hR' ϑ (Sum.inr y) =
      Sum.inr (⟨y.1.1 + hx, by linarith [y.1.2.1], by linarith [y.1.2.2]⟩, y.2) := rfl

theorem sdlD_θ_φ (z : nodeU_Sa D R) :
    sdlD_θ hx0 hy0 D hR hR' ϑ (sdlD_φ hx0 hy0 D hR ϑ z) = z := by
  rcases z with c | y
  · exact sdlD_θ_core hx0 hy0 D hR hR' ϑ c
  · simp only [sdlD_φ]
    by_cases h1 : y.1.1 < hx
    · rw [dif_pos h1]
      have hnc : ¬ (D.σx (⟨y.1.1, mem_Ici.2 y.1.2.1⟩, y.2) ∉ D.Dx ∧
          D.σx (⟨y.1.1, mem_Ici.2 y.1.2.1⟩, y.2) ∉ D.Dy) := fun hc => hc.1 (Or.inr ⟨_, rfl⟩)
      have hxp : ∃ p, D.σx p = D.σx (⟨y.1.1, mem_Ici.2 y.1.2.1⟩, y.2) := ⟨_, rfl⟩
      simp only [sdlD_θ]
      rw [dif_neg hnc, dif_pos hxp]
      have e := D.injx hxp.choose_spec
      congr 1
      refine Prod.ext (Subtype.ext ?_) ?_
      · exact congrArg (fun r : HalfP => r.1.1) e
      · exact congrArg (fun r : HalfP => r.2) e
    · rw [dif_neg h1]
      by_cases h2 : R' + hx < y.1.1
      · rw [dif_pos h2]
        set p : HalfN := (⟨y.1.1 - R, mem_Iic.2 (by linarith [y.1.2.2])⟩, y.2 - (ϑ : S1))
        have hnc : ¬ (D.σy p ∉ D.Dx ∧ D.σy p ∉ D.Dy) := fun hc => hc.2 (Or.inr ⟨_, rfl⟩)
        have hxp : ¬ ∃ p', D.σx p' = D.σy p := fun ⟨p', hp'⟩ => D.disj p' p hp'
        have hyp : ∃ p', D.σy p' = D.σy p := ⟨_, rfl⟩
        simp only [sdlD_θ]
        rw [dif_neg hnc, dif_neg hxp, dif_pos hyp]
        have e := D.injy hyp.choose_spec
        congr 1
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (hyp.choose).1.1 + R = y.1.1
          rw [congrArg (fun r : HalfN => r.1.1) e]
          simp [p]
        · change (hyp.choose).2 + (ϑ : S1) = y.2
          rw [congrArg (fun r : HalfN => r.2) e]
          simp [p]
      · rw [dif_neg h2, sdlD_θ_cyl]
        congr 1
        exact Prod.ext (Subtype.ext (show y.1.1 - hx + hx = y.1.1 by ring)) rfl

theorem sdlD_φ_θ (z : nodeU_Sa (D'') R') :
    sdlD_φ hx0 hy0 D hR ϑ (sdlD_θ hx0 hy0 D hR hR' ϑ z) = z := by
  rcases z with c | y
  · simp only [sdlD_θ]
    by_cases hc : c.1 ∉ D.Dx ∧ c.1 ∉ D.Dy
    · rw [dif_pos hc]
      rfl
    · rw [dif_neg hc]
      rcases sdlD_cases hc with hxp | hyp
      · rw [dif_pos hxp]
        have hlt := sdlD_σx_lt hxp.choose_spec
        simp only [sdlD_φ]
        rw [dif_pos hlt]
        congr 1
        apply Subtype.ext
        change D.σx (⟨(hxp.choose).1.1, _⟩, (hxp.choose).2) = c.1
        exact hxp.choose_spec
      · have hxp : ¬ ∃ p, D.σx p = c.1 := fun ⟨p, hp⟩ => by
          obtain ⟨p', hp'⟩ := hyp
          exact D.disj p p' (hp.trans hp'.symm)
        rw [dif_neg hxp, dif_pos hyp]
        have hgt := sdlD_σy_gt hyp.choose_spec
        simp only [sdlD_φ]
        rw [dif_neg (show ¬ ((hyp.choose).1.1 + R < hx) by linarith),
          dif_pos (show R' + hx < (hyp.choose).1.1 + R by linarith)]
        congr 1
        apply Subtype.ext
        change D.σy (⟨(hyp.choose).1.1 + R - R, _⟩, (hyp.choose).2 + (ϑ : S1) - (ϑ : S1)) =
          c.1
        refine (congrArg D.σy ?_).trans hyp.choose_spec
        refine Prod.ext ?_ ?_
        · exact Subtype.ext (show (hyp.choose).1.1 + R - R = (hyp.choose).1.1 by ring)
        · change (hyp.choose).2 + (ϑ : S1) - (ϑ : S1) = (hyp.choose).2
          abel
  · rw [sdlD_θ_cyl]
    simp only [sdlD_φ]
    rw [dif_neg (show ¬ (y.1.1 + hx < hx) by linarith [y.1.2.1]),
      dif_neg (show ¬ (R' + hx < y.1.1 + hx) by linarith [y.1.2.2])]
    congr 1
    exact Prod.ext (Subtype.ext (show y.1.1 + hx - hx = y.1.1 by ring)) rfl

/-- **The bijection `S_a ≃ S''_{a''}`.** -/
def sdlD_equiv : nodeU_Sa D R ≃ nodeU_Sa (D'') R' where
  toFun := sdlD_φ hx0 hy0 D hR ϑ
  invFun := sdlD_θ hx0 hy0 D hR hR' ϑ
  left_inv := sdlD_θ_φ hx0 hy0 D hR hR' ϑ
  right_inv := sdlD_φ_θ hx0 hy0 D hR hR' ϑ

/-- `φ_a` sends the marked points `M_a` to `M''_{a''}`. -/
lemma sdlD_φ_marked (i : Fin 4) :
    sdlD_φ hx0 hy0 D hR ϑ (nodeU_markedSa D R i) = nodeU_markedSa (D'') R' i := rfl

end Maps

/-- **For equal shifts the maps are those of `GWMemoir.Lem314Iso`.** -/
theorem sdlD_φ_self {h R R' : ℝ} (hh : 0 ≤ h) (hR : R = R' + h + h) (hR2 : R = R' + 2 * h)
    (ϑ : ℝ) (z : nodeU_Sa D R) : sdlD_φ hh hh D hR ϑ z = lem314_φ hh D hR2 ϑ z := by
  rcases z with c | y
  · rfl
  · rfl

/-! ## 3. Lemma 3.14 -/

section Lemma

open Trans257

/-- **Lemma 3.14 at the nodal constant map, for the disk structures `D` and `D''`** with shifts
`h_x, h_y ≥ 0` (HWZ, *Applications of Polyfold Theory I*, p. 70; `Σ' = Θ = ∅`, no `v`),
`h = (h_x + h_y)/2`:

1. the gluing parameter transformation `a ↦ a'' = α_h(a)` is smooth on `|a| < ρ_h`, with
   `α_h(0) = 0`;
2. for `0 < |a| < ρ_h`: `a'' ≠ 0`, `R(a) = R(a'') + h_x + h_y`, and the twist is unchanged;
3. for `R = R' + h_x + h_y`, `R' ≥ 0`, `φ_a : S_a ≃ S''_{a''}` is a bijection which sends `M_a`
   to `M''_{a''}`, is the identity on the core of `D`, and whose inverse on `Z''_{a''}` is
   `[s'', t] ↦ [s'' + h_x, t]`;
4. for `h_x + h_y > 0` and `a ≠ 0`, `a'' ≠ a`. -/
theorem memoir_lemma_3_14_node_shrinkXY :
    ContDiffOn ℝ ∞ (h257_α ((hx + hy) / 2)) {a : ℂ | ‖a‖ < h257_ρ ((hx + hy) / 2)} ∧
    h257_α ((hx + hy) / 2) 0 = 0 ∧
    (∀ a : ℂ, a ≠ 0 → ‖a‖ < h257_ρ ((hx + hy) / 2) →
      h257_α ((hx + hy) / 2) a ≠ 0 ∧ glLength a = glLength (h257_α ((hx + hy) / 2) a) + hx + hy ∧
        glTwist (h257_α ((hx + hy) / 2) a) = glTwist a) ∧
    (∀ (R R' : ℝ) (hR : R = R' + hx + hy) (hR' : 0 ≤ R') (ϑ : ℝ),
      (∀ i, sdlD_equiv hx0 hy0 D hR hR' ϑ (nodeU_markedSa D R i) =
        nodeU_markedSa (D'') R' i) ∧
      (∀ c : nodeU_Core D, sdlD_equiv hx0 hy0 D hR hR' ϑ (Sum.inl c) =
        Sum.inl ⟨c.1, sdlD_core_mono D hx0 hy0 c.2⟩) ∧
      ∀ y : Zcyl R', (sdlD_equiv hx0 hy0 D hR hR' ϑ).symm (Sum.inr y) =
        Sum.inr (⟨y.1.1 + hx, by linarith [y.1.2.1], by linarith [y.1.2.2]⟩, y.2)) ∧
    (0 < hx + hy → ∀ a : ℂ, a ≠ 0 → ‖a‖ < h257_ρ ((hx + hy) / 2) →
      h257_α ((hx + hy) / 2) a ≠ a) := by
  have hh : 0 ≤ (hx + hy) / 2 := by linarith
  obtain ⟨h1, h2, h3, -, h5⟩ := memoir_lemma_3_14_node_shrink hh D
  refine ⟨h1, h2, fun a ha hρ => ?_, fun R R' hR hR' ϑ =>
    ⟨sdlD_φ_marked hx0 hy0 D hR ϑ, fun _ => rfl, fun _ => rfl⟩,
    fun hpos => h5 (by linarith)⟩
  obtain ⟨e1, e2, e3⟩ := h3 a ha hρ
  exact ⟨e1, by rw [e2]; ring, e3⟩

end Lemma

/-! ## 4. The witness at `h_x = 1/4`, `h_y = 1/2` -/

/-- **Witness for unequal shifts**: at `h_x = 1/4`, `h_y = 1/2`, for the standard small disk
structure, Lemma 3.14 holds for `D` and `D''`, `D''` is not `D` and is not an equal shrinking
of `D` by `h = 3/8`, and the gluing parameter of every `0 < |a| < ρ_h` moves. -/
theorem memoir_lemma_3_14_node_shrinkXY_quarter_half :
    let hx0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
    let hy0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    (1 / 4 : ℝ) ≠ 1 / 2 ∧
    ContDiffOn ℝ ∞ (Trans257.h257_α ((1 / 4 + 1 / 2) / 2))
      {a : ℂ | ‖a‖ < Trans257.h257_ρ ((1 / 4 + 1 / 2) / 2)} ∧
    (∀ (R R' : ℝ) (hR : R = R' + 1 / 4 + 1 / 2) (hR' : 0 ≤ R') (ϑ : ℝ) (i : Fin 4),
      sdlD_equiv hx0 hy0 nodeU_stdDisks hR hR' ϑ (nodeU_markedSa nodeU_stdDisks R i) =
        nodeU_markedSa (nodeU_stdDisks.shrinkXY hx0 hy0) R' i) ∧
    (nodeU_stdDisks.shrinkXY hx0 hy0).Dx ≠ nodeU_stdDisks.Dx ∧
    (∀ hh : (0 : ℝ) ≤ (1 / 4 + 1 / 2) / 2,
      (nodeU_stdDisks.shrinkXY hx0 hy0).Dx ≠ (nodeU_stdDisks.shrink hh).Dx) ∧
    ∀ a : ℂ, a ≠ 0 → ‖a‖ < Trans257.h257_ρ ((1 / 4 + 1 / 2) / 2) →
      Trans257.h257_α ((1 / 4 + 1 / 2) / 2) a ≠ a := by
  intro hx0 hy0
  obtain ⟨h1, -, -, h4, h5⟩ := memoir_lemma_3_14_node_shrinkXY hx0 hy0 nodeU_stdDisks
  exact ⟨by norm_num, h1, fun R R' hR hR' ϑ i => (h4 R R' hR hR' ϑ).1 i,
    sdlD_ne nodeU_stdDisks hx0 hy0 (by norm_num),
    fun hh => sdlD_ne_shrink nodeU_stdDisks hx0 hy0 (by norm_num) hh, h5 (by norm_num)⟩

end GWMemoir
