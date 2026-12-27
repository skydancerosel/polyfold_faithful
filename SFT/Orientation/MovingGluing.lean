import SFT.Orientation.JoinedFloors
import SFT.Orientation.StrongConj
import SFT.Orientation.GlueExample

/-!
# Gluing maps which move with the operator

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

A gluing map `(A, Γ)` takes an operator `M` to `S ⊕ Φ`, up to compact operators, with an isomorphism `Φ`. In the frames of a chart the maps are other ones than those of the necks. They are joined by a path `(A_t, Γ_t)`, and the operators move along: `S_t A_t - Γ_t M_t` is compact for each `t`.

* **`PathNear.map_eq_of_moving`**: the value on orientations at the end of such a path is the one at the beginning, with the same sign. The maps need only be strongly continuous in `t`.
* **`PathNear.map_eq_of_homotopy`**: two maps with the same `(A, Γ)` have the same value if their paths of operators are homotopic with fixed ends, up to compact operators.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F G H G₀ H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] {M : FredholmOp E F}

/-- **The gluing along a path of gluing maps.** At the time `t` the map `(A_t, Γ_t)` takes the operator `Q_t` to `S_t ⊕ Φ_t`, up to a compact operator; `Φ_t` is an isomorphism and `ω_t` an orientation of `S_t`, continuous in `t`. If `m` is glued to `(-1)^n ω_0` by `(A_0, Γ_0)`, then `Q` takes `m` to `(-1)^n ω_1 ⊕ (1 ⊗ 1*)`.
`A_t` and `Γ_t⁻¹` are strongly continuous and locally bounded, and the compact operators `S_t A_t - Γ_t Q_t` are continuous in the norm. -/
theorem PathNear.map_eq_of_moving {A : I → E ≃L[ℝ] (G × G₀)} {Γ : I → F ≃L[ℝ] (H × H₀)} (S : C(I, FredholmOp G H)) (Φ : C(I, FredholmOp G₀ H₀)) (h₀ : ∀ t, IsIso (Φ t)) (Q : PathNear (A 1) (Γ 1) M (prodOp (S 1) (Φ 1)))
    (hA : ∀ e, Continuous fun t => A t e) (hAb : ∀ q, ∃ C, ∀ᶠ t in 𝓝 q, ‖(A t : E →L[ℝ] (G × G₀))‖ ≤ C) (hΓ : ∀ f, Continuous fun t => (Γ t).symm f) (hΓb : ∀ q, ∃ C, ∀ᶠ t in 𝓝 q, ‖((Γ t).symm : (H × H₀) →L[ℝ] F)‖ ≤ C)
    (hκ : Continuous fun t => (prodOp (S t) (Φ t)).1 ∘L (A t : E →L[ℝ] (G × G₀)) - (Γ t : F →L[ℝ] (H × H₀)) ∘L (Q.path t).1) (k : ∀ t, Near (A t) (Γ t) (Q.path t) (prodOp (S t) (Φ t))) (k₀ : Near (A 0) (Γ 0) M (prodOp (S 0) (Φ 0)))
    {ω : ∀ t, Or (S t)} (hω : IsOrn S ω) {m : Or M} {n : ℕ} (hm : totGlueOr k₀ (h₀ 0) m = sgn n (ω 0)) : Q.map m = sgn n (sumRay (ω 1) (unitOr (h₀ 1))) := by
  obtain ⟨o, ho, h0⟩ := Q.exists_isOrn m
  obtain ⟨u, hu, u0⟩ := Orientation.exists_isOrn Φ 0 (unitOr (h₀ 0))
  have u1 : u 1 = unitOr (h₀ 1) := IsOrn.unit_path Φ Φ.continuous h₀ hu u0
  have cS : Continuous fun t => prodOp (S t) (Φ t) := continuous_prodOp.comp (S.continuous.prodMk Φ.continuous)
  have h1 : IsOrn (fun t => prodOp (S t) (Φ t)) fun t => glue (k t) (o t) := IsOrn.glue_strong Q.path.continuous cS hA hAb hΓ hΓb hκ k ho
  have h2 : IsOrn (fun t => prodOp (S t) (Φ t)) fun t => sumRay (ω t) (u t) := IsOrn.sum S.continuous Φ.continuous hω hu
  have e0 : glue (k 0) (o 0) = sgn n (sumRay (ω 0) (u 0)) := by
    rw [h0, u0, ← sumRay_sgn_left, ← hm, sumRay_totGlueOr, ← glue_refl_eq_tr, glue_glue _ _ ((near_refl Q.start).trans (k 0))]
    exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _
  let P : C(I, FredholmOp (G × G₀) (H × H₀)) := ⟨fun t => prodOp (S t) (Φ t), cS⟩
  have e1 : glue (k 1) (o 1) = alongOr P (glue (k 0) (o 0)) := (alongOr_eq P h1).symm
  have e2 : sumRay (ω 1) (u 1) = alongOr P (sumRay (ω 0) (u 0)) := (alongOr_eq P h2).symm
  rw [Q.map_eq ho h0, ← u1, e2, ← Orientation.map_sgn (alongOr_injective P), ← e0]
  exact e1

/-- **Homotopic paths of operators give the same map of the orientations.** `R (t, 0)` and `R (t, 1)` are the paths of `Q` and `Q'`, `R (0, s)` is `M` and `R (1, s)` the end of `Q'`, all up to compact operators. -/
theorem PathNear.map_eq_of_homotopy {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {S : FredholmOp G H} (Q Q' : PathNear A Γ M S)
    (R : C(I × I, FredholmOp E F)) (h0 : ∀ t, Cpt (Q.path t) (R (t, 0))) (h1 : ∀ t, Cpt (Q'.path t) (R (t, 1))) (hs : ∀ s, Cpt M (R (0, s))) (he : ∀ s, Cpt (R (1, s)) (Q'.path 1)) (r : Or M) : Q.map r = Q'.map r := by
  obtain ⟨o, ho, o0⟩ := Q.exists_isOrn r
  obtain ⟨o', ho', o0'⟩ := Q'.exists_isOrn r
  obtain ⟨w, hw, w0⟩ := Orientation.exists_isOrn R (0, 0) (tr (hs 0) r)
  have cl : ∀ s : I, Continuous fun t : I => (t, s) := fun s => by fun_prop
  have cr : ∀ t : I, Continuous fun s : I => (t, s) := fun t => by fun_prop
  -- the four edges
  have e1 : ∀ s, w (0, s) = tr (hs s) r := fun s =>
    IsOrn.eq_of_eq (R.continuous.comp (cr 0)) (hw.comp (cr 0)) (IsOrn.tr (T := fun _ : I => M) continuous_const (R.continuous.comp (cr 0)) hs (isOrn_const r)) 0 w0 s
  have e2 : w (1, 0) = tr (h0 1) (o 1) :=
    IsOrn.eq_of_eq (R.continuous.comp (cl 0)) (hw.comp (cl 0)) (IsOrn.tr Q.path.continuous (R.continuous.comp (cl 0)) h0 ho) 0 ((e1 0).trans (by rw [o0, tr_trans])) 1
  have e3 : w (1, 1) = tr (h1 1) (o' 1) :=
    IsOrn.eq_of_eq (R.continuous.comp (cl 1)) (hw.comp (cl 1)) (IsOrn.tr Q'.path.continuous (R.continuous.comp (cl 1)) h1 ho') 0 ((e1 1).trans (by rw [o0', tr_trans])) 1
  have e4 : tr (he 1) (w (1, 1)) = tr (he 0) (w (1, 0)) :=
    IsOrn.eq_of_eq (f := fun _ : I => Q'.path 1) continuous_const (IsOrn.tr (R.continuous.comp (cr 1)) continuous_const he (hw.comp (cr 1))) (isOrn_const _) 0 rfl 1
  have e5 : o' 1 = tr ((h0 1).trans (he 0)) (o 1) := by
    rw [e2, e3, tr_trans _ _ (Cpt.refl _), tr_trans _ _ ((h0 1).trans (he 0)), tr_self] at e4
    exact e4
  rw [Q.map_eq ho o0, Q'.map_eq ho' o0', e5, ← glue_refl_eq_tr, glue_glue _ _ ((near_refl ((h0 1).trans (he 0))).trans Q'.stop)]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

end SFT.Orientation
