import GWMemoir.P1Kt13

/-!
# The levels of the space of all stable maps and of its bundle, for every sequence of weights

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8), for genus `0`,
three marked points, `Q = ℙ¹ = S²` and the class `[ℙ¹]`.

* `p1kt_wlevels_CT`: the double filtration of `W` for the weights `p1mob8CT.δ`;
* **`p1kt_wlevels`**: for every sequence `δ` of weights, level `(m, k)` of `W`, `0 ≤ k ≤ m + 1`,
  consists of the classes `[α, ξ]` with `α` of class `(m + 3, δ_m)` and `ξ` of class `(k + 2, δ_k)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-- **The double filtration of `W`** for the weights `p1mob8CT.δ`.  See `p1kt_wlevels`. -/
theorem p1kt_wlevels_CT :
    (∀ (m k : ℕ), k ≤ m + 1 → ∀ (i : P1hiIdx p1hiBase0 (p1kdAll p1hiBase0))
      (κ : (p1keBd i).toB.K) (ζ : Form E2 ((p1keBd i).toB.ob ((p1keBd i).toB.p κ)).dom),
      P1WiClass _ ((p1keBd i).toB.ob ((p1keBd i).toB.p κ)).u p1zfd ζ → (p1keBd i).toB.Rep κ ζ →
      (κ ∈ (p1keBd i).toB.B.doubleLevel m k ↔
        p1ktCls m ((p1keBd i).toB.ob ((p1keBd i).toB.p κ)) ∧
          P1ktForm (2 + k) _ ((p1keBd i).toB.ob ((p1keBd i).toB.p κ)).u (p1mob8CT.δ k) ζ)) ∧
    ∀ (T : P1hmShr (p1hiFam (B := p1hiBase0) (Q := p1kdAll p1hiBase0))) (m k : ℕ), k ≤ m + 1 →
      ∀ (α : P1khObj p1kr_input.zh T) (v : p1khV p1kr_input.zh T α) (ξ : p1wiFib α.1),
        P1khRepr p1kr_input.zh T α v ξ.1 →
        (P1ktWLevel p1kr_input.zh T m k (p1khTotPt p1kr_input.zh T α v) ↔
          p1ktCls m α.1 ∧ P1ktForm (2 + k) α.1.dom α.1.u (p1mob8CT.δ k) ξ.1) :=
  have hQ := (p1kdEx_all p1hiBase0).nk
  have hL := p1kd18_loc_all p1hiBase0
  ⟨fun _ _ hk i κ ζ => p1kt_wfam_level hQ hL hk i κ ζ,
    fun T _ _ hk α v ξ => p1kt_wtot_level p1kr_input.zh T hQ hL hk α v ξ⟩

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kt_wlevels_CT

/-! ## Every sequence of weights -/

section Weights

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- The class of the forms of the statement for the weights `δ`. -/
lemma p1ktForm_weights (k : ℕ) {n : ℕ} {X : NodalSurface n} {u : X.S → S2} {ξ : Form E2 X} :
    P1ktForm (2 + k) X u ((p1wtCT δ hδ).δ k) ξ ↔ P1ktForm (k + 2) X u (δ k) ξ := by
  rw [p1wtCT_δ, Nat.add_comm]

/-- **The levels of the bundle `W → Z`** of genus `0`, with three marked points and class `[ℙ¹]`
(HWZ, Memoirs AMS 1179, §1.2 for this case): **for `0 ≤ k ≤ m + 1`, level `(m, k)` of `W` consists of
the classes `[α, ξ]` with `α` of class `(m + 3, δ_m)` and `ξ` of class `(k + 2, δ_k)`**.

Let `δ` be strictly increasing with `0 < δ₀` and all `δ_m < 2π`.  `P1jcReg α.dom (m + 3) (δ m) α.u` is
the class of the map as in `p1kt_levels`.  `P1ktForm (k + 2) α.dom α.u (δ k) ξ` says that `ξ` is a
`(0,1)`-form for `jStd` along the map `u` of `α`, `H^{k+2}_loc` and continuous off the nodal points, of
class `(k + 2, δ_k)` in holomorphic polar coordinates at them, with the value `0` there by convention.
The family of charts and the bundle are those of `p1kr_theorem_1_12_weights`.

1. The regularity of the objects is `(3, δ₀)`, and the forms of class `(2, δ₀)` along an object of the
   shrunk charts, the elements of `p1wiFib`, are those of the class above for `k = 0`.
2. The class of the forms is preserved by the isomorphisms `f : α ≅ β`, acting by `ζ ↦ ζ ∘ Tf⁻¹`.
3. Let `κ` be a vector of the bundle chart `K_i → O_i` over `x = p(κ)`, with any gluing parameters,
   which represents the form `ζ` of class `(2, δ₀)` along `Ψ_i(x)`.  Then `κ ∈ (K_i)_{m,k}`
   (`doubleLevel`) if and only if the map is of class `(m + 3, δ_m)` and `ζ` of class `(k + 2, δ_k)`.
4. For a locally finite shrinking `T` of the family, let the vector `v` of the fibre `W_α` represent
   `ξ`.  The point `[α, v]` of `W` is on level `(m, k)`, that is, it is given by a vector of
   `(K_i)_{m,k}` in some bundle chart (`P1ktWLevel`), if and only if `α` is of class `(m + 3, δ_m)` and
   `ξ` of class `(k + 2, δ_k)`.
5. A point `z` of `W` is on level `(m, k)` if and only if `z = [α, v]` for some `α` and `v` with these
   properties.

The statement concerns the sets of the points of the levels; the topologies of the levels are not
compared. -/
theorem p1kt_wlevels : p1wtT.p1zfd δ hδ = δ 0 ∧
    (∀ (T : P1hmShr (p1wtT.p1hiFam δ hδ (B := p1wtT.p1hiBase0 δ hδ)
        (Q := p1wtT.p1kdAll δ hδ (p1wtT.p1hiBase0 δ hδ))))
      (α : P1khObj (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T) (ξ : Form E2 α.1.dom),
      ξ ∈ p1wiFib α.1 ↔ P1ktForm 2 α.1.dom α.1.u (δ 0) ξ) ∧
    (∀ (k : ℕ) (α β : StableMap omS2 3 3 (p1wtT.p1zfd δ hδ)) (f : α.Iso β) (ζ : Form E2 α.dom),
      P1ktForm (k + 2) β.dom β.u (δ k) (f.symm.φ.pullbackForm ζ) ↔
        P1ktForm (k + 2) α.dom α.u (δ k) ζ) ∧
    (∀ (m k : ℕ), k ≤ m + 1 → ∀ (i : p1wtT.P1hiIdx δ hδ (p1wtT.p1hiBase0 δ hδ)
        (p1wtT.p1kdAll δ hδ (p1wtT.p1hiBase0 δ hδ)))
      (κ : (p1wtT.p1keBd δ hδ i).toB.K)
      (ζ : Form E2 ((p1wtT.p1keBd δ hδ i).toB.ob ((p1wtT.p1keBd δ hδ i).toB.p κ)).dom),
      P1ktForm 2 _ ((p1wtT.p1keBd δ hδ i).toB.ob ((p1wtT.p1keBd δ hδ i).toB.p κ)).u (δ 0) ζ →
      (p1wtT.p1keBd δ hδ i).toB.Rep κ ζ →
      (κ ∈ (p1wtT.p1keBd δ hδ i).toB.B.doubleLevel m k ↔
        P1jcReg _ (m + 3) (δ m) ((p1wtT.p1keBd δ hδ i).toB.ob ((p1wtT.p1keBd δ hδ i).toB.p κ)).u ∧
          P1ktForm (k + 2) _ ((p1wtT.p1keBd δ hδ i).toB.ob ((p1wtT.p1keBd δ hδ i).toB.p κ)).u
            (δ k) ζ)) ∧
    ∀ (T : P1hmShr (p1wtT.p1hiFam δ hδ (B := p1wtT.p1hiBase0 δ hδ)
        (Q := p1wtT.p1kdAll δ hδ (p1wtT.p1hiBase0 δ hδ)))) (m k : ℕ), k ≤ m + 1 →
      (∀ (α : P1khObj (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T)
        (v : p1khV (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T α) (ξ : p1wiFib α.1),
        P1khRepr (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T α v ξ.1 →
        (P1ktWLevel (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T m k
            (p1khTotPt (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T α v) ↔
          P1jcReg α.1.dom (m + 3) (δ m) α.1.u ∧
            P1ktForm (k + 2) α.1.dom α.1.u (δ k) ξ.1)) ∧
      ∀ z : P1khTot (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T,
        P1ktWLevel (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T m k z ↔
          ∃ (α : P1khObj (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T)
            (v : p1khV (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T α) (ξ : p1wiFib α.1),
            p1khTotPt (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T α v = z ∧
            P1khRepr (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T α v ξ.1 ∧
            P1jcReg α.1.dom (m + 3) (δ m) α.1.u ∧
            P1ktForm (k + 2) α.1.dom α.1.u (δ k) ξ.1 := by
  obtain ⟨h1, h2⟩ := p1wtT.p1kt_wlevels_CT δ hδ
  have hd := p1kh_zfd δ hδ
  have hM := fun T => ((p1kr_theorem_1_12_weights δ hδ).2.2 T).2 0 0
  have h3 := fun T m k hk α v ξ hv => (h2 T m k hk α v ξ hv).trans
    (and_congr (p1ktCls_weights δ hδ m α.1) (p1ktForm_weights δ hδ k))
  refine ⟨hd, fun T α ξ => ?_, fun k α β f ζ => p1kt_form_iso (by omega) f,
    fun m k hk i κ ζ hζ hr => ?_, fun T m k hk => ⟨h3 T m k hk, fun z => ⟨fun hz => ?_, ?_⟩⟩⟩
  · rw [← hd]
    exact ((hM T).1.1 α ξ).trans p1kt_form_two.symm
  · rw [← hd] at hζ
    exact (h1 m k hk i κ ζ (p1kt_form_two.1 hζ) hr).trans
      (and_congr (p1ktCls_weights δ hδ m _) (p1ktForm_weights δ hδ k))
  · obtain ⟨-, φ, -, hφ, -⟩ := (hM T).1
    obtain ⟨α, v, rfl⟩ := p1kh_pt_surj (p1kh_hob _ T) (fun i => (p1hmZA_ok _ T i).good)
      (p1hmZA_loc _ T) (p1kh_hcov _ T) z
    have hv := (hφ α v (φ α v)).2 rfl
    exact ⟨α, v, φ α v, rfl, hv, (h3 T m k hk α v (φ α v) hv).1 hz⟩
  · rintro ⟨α, v, ξ, rfl, hv, H⟩
    exact (h3 T m k hk α v ξ hv).2 H

end Weights

end GWMemoir
