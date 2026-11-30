import GWMemoir.Lem314Disks
import GWMemoir.H257Param

/-!
# Lemma 3.14 at the nodal constant map, for a change of the small disk structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, proof of
Theorem 3.13, Lemma 3.14 (pp. 70–71).

Lemma 3.14 gives, from the universal family property (Theorem 2.19), a smooth germ
`(a, v, Θ) ↦ (a', v')` and a core-smooth germ of isomorphisms
`φ_(a,v,Θ) : (S_a, j(a, v), M_a ∪ Θ, D_a) → (S'_{a'}, j'(a', v'), (M' ∪ Σ')_{a'}, D'_{a'})`.

At the nodal constant map the domain `twoSpheres` is stable, so `Σ' = ∅` and `Θ = ∅`
(`memoir_stabilization_node`), and there is no `v` (each sphere carries three special points).
We take the two good families to differ in the small disk structure at the nodal pair: `D` and
`D' = D.shrink h` (`GWMemoir.Lem314Disks`).  For them the germ of Lemma 3.14 is explicit:

* the gluing parameter transformation is `a' = α_h(a)`, with `R(a') = R(a) - 2h` and the same
  twist (`Neck.Trans257.h257_α`); it is smooth on `|a| < ρ_h`, `α_h(0) = 0`, and `α_h(a) ≠ a`
  for `a ≠ 0` when `h > 0`;
* `φ_a : S_a = (S \ (D_x ∪ D_y)) ∪ Z_a → S'_{a'} = (S \ (D'_x ∪ D'_y)) ∪ Z'_{a'}` is the identity
  on the core of `D`, sends the points `[s, t]` of `Z_a` with `s < h` (resp. `s > R - h`) to the
  points `σ_x(s, t)` (resp. `σ_y(s - R, t - ϑ)`) of the core of `D'`, and the other points to
  `[s - h, t] ∈ Z'_{a'}` (`lem314_φ`).  Its inverse is `lem314_θ`; on `Z'_{a'}` it is
  `[s', t] ↦ [s' + h, t]`, a translation in the holomorphic polar coordinates.

## Reading

The glued surfaces are the sets `nodeU_Sa` of `GWMemoir.NodeUnif`.  The complex structure
`j(a)` of `S_a` built from `D'` is not formalized; `φ_a` is the identity of `S` on the core and a
translation in the cylinder coordinates, the two holomorphic coordinates of the pieces, so in
these coordinates it is holomorphic and preserves the marked points.  Lemma 3.14 derives the
germ from Theorem 2.19 for a general second good family; here, for this pair of families, it is
written down.

## Main results

* `lem314_φ`, `lem314_θ`, **`lem314_equiv`**: the bijection `S_a ≃ S'_{a'}` for
  `R = R' + 2h`, `R' ≥ 0`.
* `lem314_φ_marked`: it sends `M_a` to `M'_{a'}`; `lem314_θ_core`, `lem314_θ_cyl`: the formulas.
* **`memoir_lemma_3_14_node_shrink`**: Lemma 3.14 for the pair `D`, `D.shrink h`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

variable {h : ℝ} (hh : 0 ≤ h) (D : nodeU_Disks)

/-! ## 1. The points of the core of `D'` which are not in the core of `D` -/

section Collars

variable {hh D}

lemma lem314_σx_lt {c : nodeU_Core (D.shrink hh)} {p : HalfP} (hp : D.σx p = c.1) : p.1.1 < h := by
  by_contra hlt
  push Not at hlt
  apply c.2.1
  refine Or.inr ⟨(⟨p.1.1 - h, mem_Ici.2 (by linarith)⟩, p.2), ?_⟩
  rw [nodeU_Disks.shrink_σx, ← hp]
  congr 1
  refine Prod.ext (Subtype.ext ?_) rfl
  simp [lem314_shP]

lemma lem314_σy_gt {c : nodeU_Core (D.shrink hh)} {p : HalfN} (hp : D.σy p = c.1) :
    -h < p.1.1 := by
  by_contra hlt
  push Not at hlt
  apply c.2.2
  refine Or.inr ⟨(⟨p.1.1 + h, mem_Iic.2 (by linarith)⟩, p.2), ?_⟩
  rw [nodeU_Disks.shrink_σy, ← hp]
  congr 1
  refine Prod.ext (Subtype.ext ?_) rfl
  simp [lem314_shN]

/-- A point of the core of `D'` outside the core of `D` is `σ_x(p)` or `σ_y(p)`. -/
lemma lem314_cases {c : nodeU_Core (D.shrink hh)} (hc : ¬ (c.1 ∉ D.Dx ∧ c.1 ∉ D.Dy)) :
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

variable {R R' : ℝ} (hR : R = R' + 2 * h) (hR' : 0 ≤ R') (ϑ : ℝ)

include hh hR hR' in
lemma lem314_R_nonneg : 0 ≤ R := by linarith

include hR in
open Classical in
/-- **`φ_a : S_a → S'_{a'}`** (`R = R(a)`, `R' = R(a')`, `ϑ` the twist). -/
def lem314_φ : nodeU_Sa D R → nodeU_Sa (D.shrink hh) R'
  | Sum.inl c => Sum.inl ⟨c.1, lem314_core_mono hh D c.2⟩
  | Sum.inr y =>
    if h1 : y.1.1 < h then Sum.inl ⟨D.σx (⟨y.1.1, mem_Ici.2 y.1.2.1⟩, y.2), lem314_σx_core hh D h1⟩
    else if h2 : R' + h < y.1.1 then
      Sum.inl ⟨D.σy (⟨y.1.1 - R, mem_Iic.2 (by linarith [y.1.2.2])⟩, y.2 - (ϑ : S1)),
        lem314_σy_core hh D (show -h < y.1.1 - R by linarith)⟩
    else Sum.inr (⟨y.1.1 - h, by push Not at h1; linarith, by push Not at h2; linarith⟩, y.2)

include hR hR' in
open Classical in
/-- **`θ = φ_a⁻¹ : S'_{a'} → S_a`**. -/
def lem314_θ : nodeU_Sa (D.shrink hh) R' → nodeU_Sa D R
  | Sum.inr y => Sum.inr (⟨y.1.1 + h, by linarith [y.1.2.1], by linarith [y.1.2.2]⟩, y.2)
  | Sum.inl c =>
    if hc : c.1 ∉ D.Dx ∧ c.1 ∉ D.Dy then Sum.inl ⟨c.1, hc⟩
    else if hx : ∃ p, D.σx p = c.1 then
      Sum.inr (⟨hx.choose.1.1, hx.choose.1.2,
        by linarith [lem314_σx_lt hx.choose_spec]⟩, hx.choose.2)
    else if hy : ∃ p, D.σy p = c.1 then
      Sum.inr (⟨hy.choose.1.1 + R, by linarith [lem314_σy_gt hy.choose_spec],
        by linarith [mem_Iic.1 hy.choose.1.2]⟩, hy.choose.2 + (ϑ : S1))
    else Sum.inr (⟨0, le_rfl, lem314_R_nonneg hh hR hR'⟩, 0)

lemma lem314_θ_core (c : nodeU_Core D) :
    lem314_θ hh D hR hR' ϑ (Sum.inl ⟨c.1, lem314_core_mono hh D c.2⟩) = Sum.inl c := by
  simp only [lem314_θ, dif_pos c.2]
  rfl

/-- On `Z'_{a'}`, `θ[s', t] = [s' + h, t]`. -/
lemma lem314_θ_cyl (y : Zcyl R') :
    lem314_θ hh D hR hR' ϑ (Sum.inr y) =
      Sum.inr (⟨y.1.1 + h, by linarith [y.1.2.1], by linarith [y.1.2.2]⟩, y.2) := rfl

theorem lem314_θ_φ (z : nodeU_Sa D R) : lem314_θ hh D hR hR' ϑ (lem314_φ hh D hR ϑ z) = z := by
  rcases z with c | y
  · exact lem314_θ_core hh D hR hR' ϑ c
  · simp only [lem314_φ]
    by_cases h1 : y.1.1 < h
    · rw [dif_pos h1]
      have hnc : ¬ (D.σx (⟨y.1.1, mem_Ici.2 y.1.2.1⟩, y.2) ∉ D.Dx ∧
          D.σx (⟨y.1.1, mem_Ici.2 y.1.2.1⟩, y.2) ∉ D.Dy) := fun hc => hc.1 (Or.inr ⟨_, rfl⟩)
      have hx : ∃ p, D.σx p = D.σx (⟨y.1.1, mem_Ici.2 y.1.2.1⟩, y.2) := ⟨_, rfl⟩
      simp only [lem314_θ]
      rw [dif_neg hnc, dif_pos hx]
      have e := D.injx hx.choose_spec
      congr 1
      refine Prod.ext (Subtype.ext ?_) ?_
      · exact congrArg (fun r : HalfP => r.1.1) e
      · exact congrArg (fun r : HalfP => r.2) e
    · rw [dif_neg h1]
      by_cases h2 : R' + h < y.1.1
      · rw [dif_pos h2]
        set p : HalfN := (⟨y.1.1 - R, mem_Iic.2 (by linarith [y.1.2.2])⟩, y.2 - (ϑ : S1))
        have hnc : ¬ (D.σy p ∉ D.Dx ∧ D.σy p ∉ D.Dy) := fun hc => hc.2 (Or.inr ⟨_, rfl⟩)
        have hx : ¬ ∃ p', D.σx p' = D.σy p := fun ⟨p', hp'⟩ => D.disj p' p hp'
        have hy : ∃ p', D.σy p' = D.σy p := ⟨_, rfl⟩
        simp only [lem314_θ]
        rw [dif_neg hnc, dif_neg hx, dif_pos hy]
        have e := D.injy hy.choose_spec
        congr 1
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (hy.choose).1.1 + R = y.1.1
          rw [congrArg (fun r : HalfN => r.1.1) e]
          simp [p]
        · change (hy.choose).2 + (ϑ : S1) = y.2
          rw [congrArg (fun r : HalfN => r.2) e]
          simp [p]
      · rw [dif_neg h2, lem314_θ_cyl]
        congr 1
        refine Prod.ext ?_ ?_
        · exact Subtype.ext (show y.1.1 - h + h = y.1.1 by ring)
        · rfl

theorem lem314_φ_θ (z : nodeU_Sa (D.shrink hh) R') :
    lem314_φ hh D hR ϑ (lem314_θ hh D hR hR' ϑ z) = z := by
  rcases z with c | y
  · simp only [lem314_θ]
    by_cases hc : c.1 ∉ D.Dx ∧ c.1 ∉ D.Dy
    · rw [dif_pos hc]
      rfl
    · rw [dif_neg hc]
      rcases lem314_cases hc with hx | hy
      · rw [dif_pos hx]
        have hlt := lem314_σx_lt hx.choose_spec
        simp only [lem314_φ]
        rw [dif_pos hlt]
        congr 1
        apply Subtype.ext
        change D.σx (⟨(hx.choose).1.1, _⟩, (hx.choose).2) = c.1
        exact hx.choose_spec
      · have hx : ¬ ∃ p, D.σx p = c.1 := fun ⟨p, hp⟩ => by
          obtain ⟨p', hp'⟩ := hy
          exact D.disj p p' (hp.trans hp'.symm)
        rw [dif_neg hx, dif_pos hy]
        have hgt := lem314_σy_gt hy.choose_spec
        simp only [lem314_φ]
        rw [dif_neg (show ¬ ((hy.choose).1.1 + R < h) by linarith),
          dif_pos (show R' + h < (hy.choose).1.1 + R by linarith)]
        congr 1
        apply Subtype.ext
        change D.σy (⟨(hy.choose).1.1 + R - R, _⟩, (hy.choose).2 + (ϑ : S1) - (ϑ : S1)) = c.1
        refine (congrArg D.σy ?_).trans hy.choose_spec
        refine Prod.ext ?_ ?_
        · exact Subtype.ext (show (hy.choose).1.1 + R - R = (hy.choose).1.1 by ring)
        · change (hy.choose).2 + (ϑ : S1) - (ϑ : S1) = (hy.choose).2
          abel
  · rw [lem314_θ_cyl]
    simp only [lem314_φ]
    rw [dif_neg (show ¬ (y.1.1 + h < h) by linarith [y.1.2.1]),
      dif_neg (show ¬ (R' + h < y.1.1 + h) by linarith [y.1.2.2])]
    congr 1
    refine Prod.ext ?_ ?_
    · exact Subtype.ext (show y.1.1 + h - h = y.1.1 by ring)
    · rfl

/-- **The bijection `S_a ≃ S'_{a'}`.** -/
def lem314_equiv : nodeU_Sa D R ≃ nodeU_Sa (D.shrink hh) R' where
  toFun := lem314_φ hh D hR ϑ
  invFun := lem314_θ hh D hR hR' ϑ
  left_inv := lem314_θ_φ hh D hR hR' ϑ
  right_inv := lem314_φ_θ hh D hR hR' ϑ

/-- `φ_a` sends the marked points `M_a` to `M'_{a'}`. -/
lemma lem314_φ_marked (i : Fin 4) :
    lem314_φ hh D hR ϑ (nodeU_markedSa D R i) = nodeU_markedSa (D.shrink hh) R' i := rfl

end Maps

/-! ## 3. Lemma 3.14 -/

section Lemma

open Trans257

/-- **Lemma 3.14 at the nodal constant map, for the disk structures `D` and `D.shrink h`**
(HWZ, *Applications of Polyfold Theory I*, p. 70; `Σ' = Θ = ∅`, no `v`):

1. the gluing parameter transformation `a ↦ a' = α_h(a)` is smooth on `|a| < ρ_h`, with
   `α_h(0) = 0`;
2. for `0 < |a| < ρ_h`: `a' ≠ 0`, `R(a') = R(a) - 2h`, and the twist is unchanged;
3. for such `a`, `φ_a : S_a ≃ S'_{a'}` is a bijection which sends `M_a` to `M'_{a'}`, is the
   identity on the core of `D`, and whose inverse on `Z'_{a'}` is `[s', t] ↦ [s' + h, t]`;
4. for `h > 0` and `a ≠ 0`, `a' ≠ a`. -/
theorem memoir_lemma_3_14_node_shrink :
    ContDiffOn ℝ ∞ (h257_α h) {a : ℂ | ‖a‖ < h257_ρ h} ∧ h257_α h 0 = 0 ∧
    (∀ a : ℂ, a ≠ 0 → ‖a‖ < h257_ρ h →
      h257_α h a ≠ 0 ∧ glLength a = glLength (h257_α h a) + 2 * h ∧
        glTwist (h257_α h a) = glTwist a) ∧
    (∀ (R R' : ℝ) (hR : R = R' + 2 * h) (hR' : 0 ≤ R') (ϑ : ℝ),
      (∀ i, lem314_equiv hh D hR hR' ϑ (nodeU_markedSa D R i) =
        nodeU_markedSa (D.shrink hh) R' i) ∧
      (∀ c : nodeU_Core D, lem314_equiv hh D hR hR' ϑ (Sum.inl c) =
        Sum.inl ⟨c.1, lem314_core_mono hh D c.2⟩) ∧
      ∀ y : Zcyl R', (lem314_equiv hh D hR hR' ϑ).symm (Sum.inr y) =
        Sum.inr (⟨y.1.1 + h, by linarith [y.1.2.1], by linarith [y.1.2.2]⟩, y.2)) ∧
    (0 < h → ∀ a : ℂ, a ≠ 0 → ‖a‖ < h257_ρ h → h257_α h a ≠ a) := by
  have hlen : ∀ a : ℂ, a ≠ 0 → ‖a‖ < h257_ρ h →
      h257_α h a ≠ 0 ∧ glLength a = glLength (h257_α h a) + 2 * h ∧
        glTwist (h257_α h a) = glTwist a := fun a ha hρ => by
    have hok := h257_ok_of_le hh hρ.le
    refine ⟨h257_α_ne hok ha, ?_, h257_twist_α hok⟩
    rw [h257_len_α hok ha]
    ring
  refine ⟨h257_contDiffOn_α hh, h257_α_zero, hlen, fun R R' hR hR' ϑ =>
    ⟨lem314_φ_marked hh D hR ϑ, fun _ => rfl, fun _ => rfl⟩, fun hh0 a ha hρ he => ?_⟩
  obtain ⟨-, h2, -⟩ := hlen a ha hρ
  rw [he] at h2
  linarith
end Lemma

end GWMemoir
