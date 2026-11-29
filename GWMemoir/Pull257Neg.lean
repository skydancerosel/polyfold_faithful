import GWMemoir.Comp51

/-!
# Theorem 5.1 on the negative half-cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, Theorem 5.1
(p. 137).  The memoir states the theorem on `ℝ⁺ × S¹` and uses it on both sides of the node: the
`-` side is the same statement in the coordinates `(s', t')`, `s' ≤ 0`.

`GWMemoir.Comp51.memoir_theorem_5_1` gives the statement on `H^{ℓ+m,δ_m}(ℝ⁺ × S¹)`.  This file
gives it on `H^{ℓ+m,δ_m}(ℝ⁻ × S¹)` (`scHalfNegOff`; `scHalfNegOff 3 = scHalfNeg`), by the same
descent: a lift `Ψ(p, ·)` with the hypotheses `c51_MapHyp` that maps `{s < 0}` into `{s < 0}`
(`pull257_NegHyp`) preserves the maps vanishing on `(-∞, 0) × S¹`, so `[v] ↦ [v ∘ ψ̄_p]` is well
defined on the quotient, and the class `IsScFam n` descends.

## Main results

* `pull257_NegHyp`: `c51_MapHyp` and `ψ_p({s < 0}) ⊆ {s < 0}`.
* **`pull257_theorem_5_1_neg`**: `Φ(p, [v]) = [v ∘ ψ̄_p]` is sc-smooth on
  `B ⊕ H^{ℓ+m,δ_m}(ℝ⁻ × S¹)`; for a representative `v`, `Φ(p, [v]) = [w]` with `w = v ∘ ψ̄_p`
  almost everywhere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg Zs famMap famDom IsScFam FamC isScFam_const scHalfNegOff
  vanishHOff isClosed_vanishHOff vanishLp mem_vanishLp val_toBaseOff scCylOff)
open GWMemoir.Reparam255Disc (rpD_descOp)

noncomputable section

namespace GWMemoir.Comp51

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {B : Set P} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}
variable (ℓ : ℕ) (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs)

/-- **The hypotheses on the negative half-cylinder**: `c51_MapHyp`, and `ψ_p` maps `{s < 0}` into
`{s < 0}`. -/
structure pull257_NegHyp (B : Set P) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) : Prop extends c51_MapHyp B Ψ where
  neg : ∀ p ∈ B, ∀ x : ℝ × ℝ, x.1 < 0 → (Ψ (p, x)).1 < 0

/-- The subspace of `E_m` of maps vanishing on `(-∞, 0) × S¹`. -/
abbrev pull257_vanN : Submodule ℝ ((Zs δs h0 hmono ℓ) 0) :=
  vanishHOff ℓ δs h0 hmono (Iio 0) measurableSet_Iio

lemma pull257_mem_levelSubN {m : ℕ} {u : (Zs δs h0 hmono ℓ) m} :
    u ∈ (Zs δs h0 hmono ℓ).levelSub (pull257_vanN ℓ δs h0 hmono) m ↔
      ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → valCLM (ℓ + m) (δ_nonneg δs h0 hmono m) u y = 0 := by
  rw [ScBanach.mem_levelSub]
  have := val_toBaseOff ℓ δs h0 hmono m u
  exact (Iff.of_eq (congrArg (· ∈ vanishLp (Iio (0 : ℝ)) measurableSet_Iio) this)).trans
    mem_vanishLp

/-- **`v ↦ v ∘ ψ̄_p` preserves the maps vanishing on `(-∞, 0) × S¹`.** -/
theorem pull257_presN (h : pull257_NegHyp B Ψ) {p : P} (hp : p ∈ B) (m : ℕ)
    (u : (Zs δs h0 hmono ℓ) m)
    (hu : u ∈ (Zs δs h0 hmono ℓ).levelSub (pull257_vanN ℓ δs h0 hmono) m) :
    c51_core ℓ δs h0 hmono (fun _ => 1) Ψ p m u ∈
      (Zs δs h0 hmono ℓ).levelSub (pull257_vanN ℓ δs h0 hmono) m := by
  rw [pull257_mem_levelSubN] at hu ⊢
  obtain ⟨c, M, hψ⟩ := h.hyp.cond hp
  have hu' := (c51_quasi hψ).ae hu
  filter_upwards [c51_coeFn_core ℓ δs h0 hmono h.toc51_MapHyp hp m u, hu'] with x e1 e2 hx
  rw [e1, e2 (h.neg p hp x hx)]

/-- `H^{ℓ+m,δ_m}(ℝ⁻ × S¹)`. -/
abbrev pull257_Hneg : ScBanach := scHalfNegOff ℓ δs h0 hmono

/-- The restriction map `H^{ℓ+m,δ_m}(ℝ × S¹) → H^{ℓ+m,δ_m}(ℝ⁻ × S¹)`, `v ↦ [v]`. -/
abbrev pull257_mkN : ScOperator (Zs δs h0 hmono ℓ) (pull257_Hneg ℓ δs h0 hmono) :=
  (scCylOff ℓ δs h0 hmono).quotientMap (isClosed_vanishHOff ℓ δs h0 hmono (Iio 0) measurableSet_Iio)

open Classical in
/-- **The family `p ↦ ([v] ↦ [v ∘ ψ̄_p])` on `H^{ℓ+m,δ_m}(ℝ⁻ × S¹)`** (`0` for `p ∉ B`). -/
def pull257_Tneg (h : pull257_NegHyp B Ψ) (p : P) :
    ScOperator (pull257_Hneg ℓ δs h0 hmono) (pull257_Hneg ℓ δs h0 hmono) :=
  if hp : p ∈ B then
    rpD_descOp (isClosed_vanishHOff ℓ δs h0 hmono (Iio 0) measurableSet_Iio)
      (c51_core ℓ δs h0 hmono (fun _ => 1) Ψ p)
      (fun m u hu => pull257_presN ℓ δs h0 hmono h hp m u hu)
  else ScOperator.zeroOp _ _

lemma pull257_Tneg_mk (h : pull257_NegHyp B Ψ) {p : P} (hp : p ∈ B) (m : ℕ)
    (u : (Zs δs h0 hmono ℓ) m) :
    pull257_Tneg ℓ δs h0 hmono h p m (pull257_mkN ℓ δs h0 hmono m u) =
      pull257_mkN ℓ δs h0 hmono m (c51_core ℓ δs h0 hmono (fun _ => 1) Ψ p m u) := by
  have e : pull257_Tneg ℓ δs h0 hmono h p =
      rpD_descOp (isClosed_vanishHOff ℓ δs h0 hmono (Iio 0) measurableSet_Iio)
        (c51_core ℓ δs h0 hmono (fun _ => 1) Ψ p)
        (fun m u hu => pull257_presN ℓ δs h0 hmono h hp m u hu) := dif_pos hp
  rw [e]
  rfl

theorem pull257_isScFam_Tneg (h : pull257_NegHyp B Ψ) (n : ℕ) :
    IsScFam n P (pull257_Hneg ℓ δs h0 hmono) (pull257_Hneg ℓ δs h0 hmono) B
      (pull257_Tneg ℓ δs h0 hmono h) :=
  IsScFam.descend h.isOpen (pull257_mkN ℓ δs h0 hmono) (fun _ => Submodule.mkQ_surjective _)
    (S := fun a => (pull257_mkN ℓ δs h0 hmono).comp
      ((c51_core ℓ δs h0 hmono (fun _ => 1) Ψ a).comp (ScOperator.id _)))
    (fun _ ha m x => pull257_Tneg_mk ℓ δs h0 hmono h ha m x)
    ((c51_isScFam ℓ δs h0 hmono n h.hyp).sandwich _ _)

/-- **The map `Φ(p, [v]) = [v ∘ ψ̄_p]`** on `P ⊕ H^{ℓ+m,δ_m}(ℝ⁻ × S¹)`. -/
def pull257_Φneg (h : pull257_NegHyp B Ψ) :
    ((ScBanach.const P).prod (pull257_Hneg ℓ δs h0 hmono)) 0 → (pull257_Hneg ℓ δs h0 hmono) 0 :=
  famMap (pull257_Tneg ℓ δs h0 hmono h)

/-- **Theorem 5.1 on the negative half-cylinder** (HWZ, *Applications of Polyfold Theory I*,
p. 137, on the `-` side of the node): for a family `ψ_p = Ψ(p, ·)` with the hypotheses
`pull257_NegHyp` on an open `B` of a finite-dimensional space, `Φ(p, [v]) = [v ∘ ψ̄_p]` is
sc-smooth on `B ⊕ H^{ℓ+m,δ_m}(ℝ⁻ × S¹)`; for a representative `v`, `Φ(p, [v]) = [w]` with
`w = v ∘ ψ̄_p` almost everywhere. -/
theorem pull257_theorem_5_1_neg (h : pull257_NegHyp B Ψ) :
    IsScSmooth (famDom (pull257_Hneg ℓ δs h0 hmono) B) (pull257_Φneg ℓ δs h0 hmono h) ∧
      ∀ p ∈ B, ∀ u : (Zs δs h0 hmono ℓ) 0, ∃ w : (Zs δs h0 hmono ℓ) 0,
        pull257_Φneg ℓ δs h0 hmono h (p, pull257_mkN ℓ δs h0 hmono 0 u) =
          pull257_mkN ℓ δs h0 hmono 0 w ∧
        (valCLM _ _ w : ℝ × ℝ → ℝ) =ᵐ[cyl]
          fun x => valCLM _ _ u (c51_bar (fun y => Ψ (p, y)) x) :=
  ⟨fun n => (pull257_isScFam_Tneg ℓ δs h0 hmono h n).isSck h.isOpen,
    fun _ hp u => ⟨_, pull257_Tneg_mk ℓ δs h0 hmono h hp 0 u,
      c51_coeFn_core ℓ δs h0 hmono h.toc51_MapHyp hp 0 u⟩⟩

end GWMemoir.Comp51
