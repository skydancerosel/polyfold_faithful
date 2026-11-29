import GWMemoir.Comp51NF
import GWMemoir.Reparam255Disc

/-!
# Theorem 5.1: composition with `id + d + r` is sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, Theorem 5.1,
p. 137, proof pp. 139–147 ((5.11)–(5.20), Lemmas 5.2 and 5.3).

**Statement in the memoir.**  Let `φ_{a,v} : ℝ⁺ × S¹ → ℝ⁺ × S¹`, `(a, v) ∈ B_δ ⊕ V`, be
diffeomorphisms of the form `φ_{a,v}(s, t) = (s, t) + d(a, v) + r(a, v)(s, t)` with `d` smooth and
`r : B_δ ⊕ V → H^{m,ε}(ℝ⁺ × S¹)` smooth for every `m ≥ 3` and `0 < ε < 2π`.  Then
`Φ(a, v, u) = u ∘ φ_{a,v}` is well-defined and sc-smooth on `B_δ ⊕ V ⊕ H^{3,δ₀}(ℝ⁺ × S¹)`.

**The setting of the formalization.**
* The cylinder is `ℝ × S¹`, with functions on `ℝ²` `1`-periodic in `t`; a map of the cylinder is
  given by a lift `ψ : ℝ² → ℝ²`, `ψ(s, t + 1) = ψ(s, t) + (0, 1)`, and acts on the strip
  `ℝ × (0, 1]` through `ψ̄ = (ψ¹, ψ² mod 1)` (`c51_bar`).  The scale is
  `E_m = H^{ℓ+m,δ_m}(ℝ × S¹)` (`Zs δ h0 hmono ℓ`) for any `ℓ` (the memoir: `ℓ = 3`) and strictly
  increasing weights `δ_m ≥ 0`; the parameters `(a, v)` range over an open set `B` of a
  finite-dimensional space `P`; the functions are real-valued (for `ℝⁿ`-valued maps `Φ` acts
  componentwise).
* The hypotheses are the ones the proof uses (`c51_MapHyp`): periodicity, injectivity modulo
  `ℤ (0, 1)`, all derivatives of `DΨ` bounded (5.14), `|det Dψ_p| ≥ c > 0` (5.16b) and
  `|ψ_p¹(x) - s| ≤ M` (5.16a), locally uniformly in `p`.  For the normal form
  `Ψ(p, x) = x + d(p) + r(p, x)` they follow from: all derivatives of `r` bounded, `D_x r → 0`
  as `|s| → ∞` (locally uniformly in `p`), and `ψ_p` injective modulo `ℤ (0, 1)` with invertible
  derivative (`c51_NormalForm.mapHyp`).  The memoir obtains the bounds of `r` from
  `r ∈ H^{m,ε}` for all `m` by the Sobolev embedding; we take the bounds as the hypothesis.
* **The half-cylinder** `H^{ℓ+m,δ_m}(ℝ⁺ × S¹)` is the restriction scale `scHalfPosOff`, the
  quotient of `H^{ℓ+m,δ_m}(ℝ × S¹)` by the maps vanishing on `(0, ∞) × S¹`
  (`scHalfPosOff 3 = scHalfPos`).  A map `φ_{a,v}` of `ℝ⁺ × S¹` enters through a lift `Ψ(p, ·)`
  defined on all of `ℝ²` with the hypotheses above that maps `{s > 0}` into `{s > 0}`
  (`c51_PosHyp`); then `[u] ↦ [u ∘ ψ̄_p]` is well defined on the quotient.

**Proof.**  The family `p ↦ (u ↦ b_p · (u ∘ ψ̄_p))` of operators on every level (`c51_opH`, with
the explicit bound (5.20) `c51_norm_opH_le`) is in the class `IsScFam n` for every `n`
(`c51_isScFam`): it is continuous on `B × E_m` (`c51_famC`, Lemma 5.2), and its derivative in `p`
is a sum of three families of the same form applied to `u`, `∂_s u`, `∂_t u` (`c51_famD`,
Lemma 5.3), with the class of coefficients with bounded derivatives (`c51_Bdd`) closed under the
operations involved.  `IsScFam.isSck` gives sc^n of `(p, u) ↦ u ∘ ψ̄_p`, and `IsScFam.descend`
passes the class to the half-cylinder.

## Main results

* **`memoir_theorem_5_1_cyl`**: `Φ(p, u) = u ∘ ψ̄_p` is sc-smooth on `B ⊕ H^{ℓ+m,δ_m}(ℝ × S¹)`.
* **`memoir_theorem_5_1`**: the same on `B ⊕ H^{ℓ+m,δ_m}(ℝ⁺ × S¹)`, `Φ(p, [u]) = [u ∘ ψ̄_p]`.
* **`memoir_theorem_5_1_nf`**: the normal form `ψ_p = id + d(p) + r(p, ·)` on the half-cylinder.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg Zs famMap famDom IsScFam FamC isScFam_const scHalfPosOff
  vanishHOff isClosed_vanishHOff vanishLp mem_vanishLp val_toBaseOff scCylOff)
open GWMemoir.Reparam255Disc (rpD_descOp)

noncomputable section

namespace GWMemoir.Comp51

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {B : Set P} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}
variable (ℓ : ℕ) (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs)

/-! ## 1. The full cylinder -/

/-- **The map `Φ(p, u) = u ∘ ψ̄_p`** on `P ⊕ E`, `E_m = H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
def c51_Φ (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) :
    ((ScBanach.const P).prod (Zs δs h0 hmono ℓ)) 0 → (Zs δs h0 hmono ℓ) 0 :=
  famMap (c51_core ℓ δs h0 hmono (fun _ => 1) Ψ)

/-- On every level, `Φ(p, ·)` is `u ↦ u ∘ ψ̄_p` almost everywhere. -/
theorem c51_coeFn_core (h : c51_MapHyp B Ψ) {p : P} (hp : p ∈ B) (m : ℕ)
    (u : H (ℓ + m) (δ_nonneg δs h0 hmono m)) :
    (valCLM _ _ (c51_core ℓ δs h0 hmono (fun _ => 1) Ψ p m u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => valCLM _ _ u (c51_bar (fun y => Ψ (p, y)) x) := by
  filter_upwards [c51_coeFn_opH (h.hyp.ok hp) u] with x hx
  rw [← one_mul (valCLM _ _ u (c51_bar (fun y => Ψ (p, y)) x))]
  exact hx

/-- **Theorem 5.1 on the full cylinder**: for a family `ψ_p = Ψ(p, ·)` with the hypotheses
`c51_MapHyp` on an open `B` of a finite-dimensional space, `Φ(p, u) = u ∘ ψ̄_p` is sc-smooth on
`B ⊕ H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
theorem memoir_theorem_5_1_cyl (h : c51_MapHyp B Ψ) :
    IsScSmooth (famDom (Zs δs h0 hmono ℓ) B) (c51_Φ ℓ δs h0 hmono Ψ) ∧
      ∀ p ∈ B, ∀ u : (Zs δs h0 hmono ℓ) 0,
        (valCLM _ _ (c51_Φ ℓ δs h0 hmono Ψ (p, u)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
          fun x => valCLM _ _ u (c51_bar (fun y => Ψ (p, y)) x) :=
  ⟨fun n => (c51_isScFam ℓ δs h0 hmono n h.hyp).isSck h.isOpen,
    fun _ hp u => c51_coeFn_core ℓ δs h0 hmono h hp 0 u⟩

/-! ## 2. The half-cylinder -/

/-- **The hypotheses on the half-cylinder**: `c51_MapHyp`, and `ψ_p` maps `{s > 0}` into
`{s > 0}`. -/
structure c51_PosHyp (B : Set P) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) : Prop extends c51_MapHyp B Ψ where
  pos : ∀ p ∈ B, ∀ x : ℝ × ℝ, 0 < x.1 → 0 < (Ψ (p, x)).1

/-- The subspace of `E_m` of maps vanishing on `(0, ∞) × S¹`. -/
abbrev c51_van : Submodule ℝ ((Zs δs h0 hmono ℓ) 0) :=
  vanishHOff ℓ δs h0 hmono (Ioi 0) measurableSet_Ioi

lemma c51_mem_levelSub {m : ℕ} {u : (Zs δs h0 hmono ℓ) m} :
    u ∈ (Zs δs h0 hmono ℓ).levelSub (c51_van ℓ δs h0 hmono) m ↔
      ∀ᵐ y ∂cyl, y.1 ∈ Ioi (0 : ℝ) → valCLM (ℓ + m) (δ_nonneg δs h0 hmono m) u y = 0 := by
  rw [ScBanach.mem_levelSub]
  have := val_toBaseOff ℓ δs h0 hmono m u
  exact (Iff.of_eq (congrArg (· ∈ vanishLp (Ioi (0 : ℝ)) measurableSet_Ioi) this)).trans
    mem_vanishLp

/-- **`u ↦ u ∘ ψ̄_p` preserves the maps vanishing on `(0, ∞) × S¹`.** -/
theorem c51_pres (h : c51_PosHyp B Ψ) {p : P} (hp : p ∈ B) (m : ℕ) (u : (Zs δs h0 hmono ℓ) m)
    (hu : u ∈ (Zs δs h0 hmono ℓ).levelSub (c51_van ℓ δs h0 hmono) m) :
    c51_core ℓ δs h0 hmono (fun _ => 1) Ψ p m u ∈
      (Zs δs h0 hmono ℓ).levelSub (c51_van ℓ δs h0 hmono) m := by
  rw [c51_mem_levelSub] at hu ⊢
  obtain ⟨c, M, hψ⟩ := h.hyp.cond hp
  have hu' := (c51_quasi hψ).ae hu
  filter_upwards [c51_coeFn_core ℓ δs h0 hmono h.toc51_MapHyp hp m u, hu'] with x e1 e2 hx
  rw [e1, e2 (h.pos p hp x hx)]

/-- `H^{ℓ+m,δ_m}(ℝ⁺ × S¹)`. -/
abbrev c51_Hpos : ScBanach := scHalfPosOff ℓ δs h0 hmono

/-- The restriction map `H^{ℓ+m,δ_m}(ℝ × S¹) → H^{ℓ+m,δ_m}(ℝ⁺ × S¹)`, `u ↦ [u]`. -/
abbrev c51_mk : ScOperator (Zs δs h0 hmono ℓ) (c51_Hpos ℓ δs h0 hmono) :=
  (scCylOff ℓ δs h0 hmono).quotientMap (isClosed_vanishHOff ℓ δs h0 hmono (Ioi 0) measurableSet_Ioi)

open Classical in
/-- **The family `p ↦ ([u] ↦ [u ∘ ψ̄_p])` on `H^{ℓ+m,δ_m}(ℝ⁺ × S¹)`** (`0` for `p ∉ B`). -/
def c51_Tpos (h : c51_PosHyp B Ψ) (p : P) :
    ScOperator (c51_Hpos ℓ δs h0 hmono) (c51_Hpos ℓ δs h0 hmono) :=
  if hp : p ∈ B then
    rpD_descOp (isClosed_vanishHOff ℓ δs h0 hmono (Ioi 0) measurableSet_Ioi)
      (c51_core ℓ δs h0 hmono (fun _ => 1) Ψ p) (fun m u hu => c51_pres ℓ δs h0 hmono h hp m u hu)
  else ScOperator.zeroOp _ _

lemma c51_Tpos_mk (h : c51_PosHyp B Ψ) {p : P} (hp : p ∈ B) (m : ℕ)
    (u : (Zs δs h0 hmono ℓ) m) :
    c51_Tpos ℓ δs h0 hmono h p m (c51_mk ℓ δs h0 hmono m u) =
      c51_mk ℓ δs h0 hmono m (c51_core ℓ δs h0 hmono (fun _ => 1) Ψ p m u) := by
  have e : c51_Tpos ℓ δs h0 hmono h p =
      rpD_descOp (isClosed_vanishHOff ℓ δs h0 hmono (Ioi 0) measurableSet_Ioi)
        (c51_core ℓ δs h0 hmono (fun _ => 1) Ψ p)
        (fun m u hu => c51_pres ℓ δs h0 hmono h hp m u hu) := dif_pos hp
  rw [e]
  rfl

theorem c51_isScFam_Tpos (h : c51_PosHyp B Ψ) (n : ℕ) :
    IsScFam n P (c51_Hpos ℓ δs h0 hmono) (c51_Hpos ℓ δs h0 hmono) B
      (c51_Tpos ℓ δs h0 hmono h) :=
  IsScFam.descend h.isOpen (c51_mk ℓ δs h0 hmono) (fun _ => Submodule.mkQ_surjective _)
    (S := fun a => (c51_mk ℓ δs h0 hmono).comp
      ((c51_core ℓ δs h0 hmono (fun _ => 1) Ψ a).comp (ScOperator.id _)))
    (fun _ ha m x => c51_Tpos_mk ℓ δs h0 hmono h ha m x)
    ((c51_isScFam ℓ δs h0 hmono n h.hyp).sandwich _ _)

/-- **The map `Φ(p, [u]) = [u ∘ ψ̄_p]`** on `P ⊕ H^{ℓ+m,δ_m}(ℝ⁺ × S¹)`. -/
def c51_Φpos (h : c51_PosHyp B Ψ) :
    ((ScBanach.const P).prod (c51_Hpos ℓ δs h0 hmono)) 0 → (c51_Hpos ℓ δs h0 hmono) 0 :=
  famMap (c51_Tpos ℓ δs h0 hmono h)

/-- **Theorem 5.1** (HWZ, *Applications of Polyfold Theory I*, p. 137), in the setting of the
formalization (see the module docstring): for a family `ψ_p = Ψ(p, ·)` with the hypotheses
`c51_PosHyp` on an open `B` of a finite-dimensional space, `Φ(p, [u]) = [u ∘ ψ̄_p]` is
sc-smooth on `B ⊕ H^{ℓ+m,δ_m}(ℝ⁺ × S¹)`; for a representative `u`, `Φ(p, [u]) = [w]` with
`w = u ∘ ψ̄_p` almost everywhere. -/
theorem memoir_theorem_5_1 (h : c51_PosHyp B Ψ) :
    IsScSmooth (famDom (c51_Hpos ℓ δs h0 hmono) B) (c51_Φpos ℓ δs h0 hmono h) ∧
      ∀ p ∈ B, ∀ u : (Zs δs h0 hmono ℓ) 0, ∃ w : (Zs δs h0 hmono ℓ) 0,
        c51_Φpos ℓ δs h0 hmono h (p, c51_mk ℓ δs h0 hmono 0 u) = c51_mk ℓ δs h0 hmono 0 w ∧
        (valCLM _ _ w : ℝ × ℝ → ℝ) =ᵐ[cyl]
          fun x => valCLM _ _ u (c51_bar (fun y => Ψ (p, y)) x) :=
  ⟨fun n => (c51_isScFam_Tpos ℓ δs h0 hmono h n).isSck h.isOpen,
    fun _ hp u => ⟨_, c51_Tpos_mk ℓ δs h0 hmono h hp 0 u,
      c51_coeFn_core ℓ δs h0 hmono h.toc51_MapHyp hp 0 u⟩⟩

/-! ## 3. The normal form -/

/-- **Theorem 5.1 for the normal form** `ψ_p = id + d(p) + r(p, ·)`: with the hypotheses
`c51_NormalForm` on `d, r` and `ψ_p({s > 0}) ⊆ {s > 0}`, `Φ(p, [u]) = [u ∘ ψ̄_p]` is sc-smooth on
`B ⊕ H^{ℓ+m,δ_m}(ℝ⁺ × S¹)`. -/
theorem memoir_theorem_5_1_nf {d : P → ℝ × ℝ} {r : P × (ℝ × ℝ) → ℝ × ℝ}
    (h : c51_NormalForm B d r) (hpos : ∀ p ∈ B, ∀ x : ℝ × ℝ, 0 < x.1 → 0 < (c51_nf d r (p, x)).1) :
    IsScSmooth (famDom (c51_Hpos ℓ δs h0 hmono) B)
        (c51_Φpos ℓ δs h0 hmono (⟨h.mapHyp, hpos⟩ : c51_PosHyp B (c51_nf d r))) ∧
      ∀ p ∈ B, ∀ u : (Zs δs h0 hmono ℓ) 0, ∃ w : (Zs δs h0 hmono ℓ) 0,
        c51_Φpos ℓ δs h0 hmono (⟨h.mapHyp, hpos⟩ : c51_PosHyp B (c51_nf d r))
            (p, c51_mk ℓ δs h0 hmono 0 u) = c51_mk ℓ δs h0 hmono 0 w ∧
        (valCLM _ _ w : ℝ × ℝ → ℝ) =ᵐ[cyl]
          fun x => valCLM _ _ u (c51_bar (fun y => c51_nf d r (p, y)) x) :=
  memoir_theorem_5_1 ℓ δs h0 hmono ⟨h.mapHyp, hpos⟩

end GWMemoir.Comp51
