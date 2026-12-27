import SFT.Orientation.TotGlueComm
import SFT.Orientation.FillGlue
import SFT.Orientation.StabFamily

/-!
# Gluing maps along a path of operators

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4–6.6.

A total gluing map takes the operator `T` of a building to an operator at a glued surface only up to a compact operator and an operator which is small in the norm. The orientations go from `T` to the glued operator along a path of Fredholm operators.

* `alongOr P`: the transport of orientations along a path `P`, continuous in the norm.
* `PathNear A Γ T S`: a path from a compact perturbation of `T` to an operator which `(A, Γ)` takes to `S` up to a compact operator. `PathNear.map`: the map of the orientations; for a constant path it is `glue` (`map_ofNear`).
* **`PathNear.map_congr`**: only the classes of the operators of the path modulo compact operators matter.
* `PathNear.after`, `PathNear.before`, `PathNear.addLeft`: composition with maps `Near`, and the sum with a fixed operator.
* **`PathNear.ofFill`**: the path from an operator to the linearization of a filled section; the map is the one by the total gluing maps of the filler.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F G H E' F' G' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G'] [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H']

/-! ## 1. The transport along a path -/

/-- **The transport of an orientation along a path** of Fredholm operators. -/
def alongOr (P : C(I, FredholmOp E F)) (r : Or (P 0)) : Or (P 1) := (exists_isOrn P 0 r).choose 1

/-- It is given by every orientation along the path. -/
theorem alongOr_eq (P : C(I, FredholmOp E F)) {o : ∀ t, Or (P t)} (ho : IsOrn P o) : alongOr P (o 0) = o 1 :=
  IsOrn.eq_of_eq P.continuous (exists_isOrn P 0 (o 0)).choose_spec.1 ho 0 (exists_isOrn P 0 (o 0)).choose_spec.2 1

theorem alongOr_injective (P : C(I, FredholmOp E F)) : Function.Injective (alongOr P) := fun r r' h => by
  have h1 := (exists_isOrn P 0 r).choose_spec
  have h2 := (exists_isOrn P 0 r').choose_spec
  exact h1.2.symm.trans ((IsOrn.eq_of_eq P.continuous h1.1 h2.1 1 h 0).trans h2.2)

/-! ## 2. Gluing maps along a path -/

/-- **A gluing map along a path**: `P 0 - T` is compact, and `(A, Γ)` takes `P 1` to `S` up to a compact operator. -/
structure PathNear (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) (T : FredholmOp E F) (S : FredholmOp G H) where
  path : C(I, FredholmOp E F)
  start : Cpt T (path 0)
  stop : Near A Γ (path 1) S

namespace PathNear

variable {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {T : FredholmOp E F} {S : FredholmOp G H} (h : PathNear A Γ T S)

/-- The map of the orientations. -/
def map (r : Or T) : Or S := glue h.stop (alongOr h.path (tr h.start r))

theorem map_eq {o : ∀ t, Or (h.path t)} (ho : IsOrn h.path o) {r : Or T} (h0 : o 0 = tr h.start r) : h.map r = glue h.stop (o 1) := by rw [map, ← h0, alongOr_eq _ ho]

theorem exists_isOrn (r : Or T) : ∃ o : ∀ t, Or (h.path t), IsOrn h.path o ∧ o 0 = tr h.start r := Orientation.exists_isOrn h.path 0 _

theorem map_injective : Function.Injective h.map := (glue_injective h.stop).comp ((alongOr_injective h.path).comp (tr_injective h.start))

theorem map_sgn (n : ℕ) (r : Or T) : h.map (sgn n r) = sgn n (h.map r) := Orientation.map_sgn h.map_injective n r

/-- **Only the classes modulo compact operators matter.** -/
theorem map_congr {A' : E ≃L[ℝ] G} {Γ' : F ≃L[ℝ] H} (h' : PathNear A' Γ' T S) (hA : ∀ v, A v = A' v) (hΓ : ∀ v, Γ v = Γ' v) (hc : ∀ t, Cpt (h.path t) (h'.path t)) (r : Or T) : h.map r = h'.map r := by
  obtain ⟨o, ho, h0⟩ := h.exists_isOrn r
  have ho' : IsOrn h'.path fun t => tr (hc t) (o t) := ho.tr h.path.continuous h'.path.continuous hc
  rw [h.map_eq ho h0, h'.map_eq ho' (by rw [h0, tr_trans _ _ (h.start.trans (hc 0))]), ← glue_refl_eq_tr, glue_glue _ _ ((near_refl (hc 1)).trans h'.stop)]
  exact glue_congr _ _ hA hΓ _

/-- A gluing map without a path. -/
def ofNear (h : Near A Γ T S) : PathNear A Γ T S := ⟨.const I T, Cpt.refl T, h⟩

theorem map_ofNear (h : Near A Γ T S) (r : Or T) : (ofNear h).map r = glue h r := by
  rw [(ofNear h).map_eq (o := fun _ => r) (isOrn_const r) (tr_self _ _).symm]; rfl

/-- First along the path, then a map `Near`. -/
def after {A' : G ≃L[ℝ] G'} {Γ' : H ≃L[ℝ] H'} {R : FredholmOp G' H'} (k : Near A' Γ' S R) : PathNear (A.trans A') (Γ.trans Γ') T R := ⟨h.path, h.start, h.stop.trans k⟩

theorem map_after {A' : G ≃L[ℝ] G'} {Γ' : H ≃L[ℝ] H'} {R : FredholmOp G' H'} (k : Near A' Γ' S R) (r : Or T) : (h.after k).map r = glue k (h.map r) := (glue_glue h.stop k (h.stop.trans k) _).symm

/-- The conjugate of a path. -/
def conjPath (A' : E ≃L[ℝ] G) (Γ' : F ≃L[ℝ] H) (P : C(I, FredholmOp E F)) : C(I, FredholmOp G H) :=
  ⟨fun t => conjOp A' Γ' (P t), continuous_conjOp_family P.continuous (A := fun _ => A') (Γ := fun _ => Γ') continuous_const continuous_const⟩

/-- First a map `Near`, then along the path. -/
def before {A' : E' ≃L[ℝ] E} {Γ' : F' ≃L[ℝ] F} {R : FredholmOp E' F'} (k : Near A' Γ' R T) : PathNear (A'.trans A) (Γ'.trans Γ) R S where
  path := conjPath A'.symm Γ'.symm h.path
  start := (show Cpt (conjOp A'.symm Γ'.symm T) R from k.symm).symm.trans (Cpt.conj A'.symm Γ'.symm (conjOp_spec _ _ _) (conjOp_spec _ _ _) h.start)
  stop := (near_of_eq (conjOp_spec A'.symm Γ'.symm (h.path 1))).symm.trans h.stop

theorem map_before {A' : E' ≃L[ℝ] E} {Γ' : F' ≃L[ℝ] F} {R : FredholmOp E' F'} (k : Near A' Γ' R T) (r : Or R) : (h.before k).map r = h.map (glue k r) := by
  obtain ⟨o, ho, h0⟩ := h.exists_isOrn (glue k r)
  have c : ∀ t, Near A'.symm Γ'.symm (h.path t) (conjOp A'.symm Γ'.symm (h.path t)) := fun t => near_of_eq (conjOp_spec _ _ _)
  have ho' : IsOrn (h.before k).path fun t => glue (c t) (o t) := IsOrn.glue h.path.continuous (h.before k).path.continuous continuous_const continuous_const c ho
  rw [h.map_eq ho h0, (h.before k).map_eq ho' ?_]
  · have a1 : ∀ v, (A'.symm.trans (A'.trans A)) v = A v := fun v => congrArg A (A'.apply_symm_apply v)
    have a2 : ∀ v, (Γ'.symm.trans (Γ'.trans Γ)) v = Γ v := fun v => congrArg Γ (Γ'.apply_symm_apply v)
    exact (glue_glue (c 1) (h.before k).stop ((c 1).trans (h.before k).stop) (o 1)).trans (glue_congr ((c 1).trans (h.before k).stop) h.stop a1 a2 (o 1))
  · have n1 := near_refl h.start
    have e1 : o 0 = glue (k.trans n1) r := by rw [h0, ← glue_refl_eq_tr, glue_glue k n1 (k.trans n1)]
    have a1 : ∀ v, ((A'.trans (ContinuousLinearEquiv.refl ℝ E)).trans A'.symm) v = ContinuousLinearEquiv.refl ℝ E' v := fun v => A'.symm_apply_apply v
    have a2 : ∀ v, ((Γ'.trans (ContinuousLinearEquiv.refl ℝ F)).trans Γ'.symm) v = ContinuousLinearEquiv.refl ℝ F' v := fun v => Γ'.symm_apply_apply v
    exact ((congrArg (glue (c 0)) e1).trans (glue_glue (k.trans n1) (c 0) ((k.trans n1).trans (c 0)) r)).trans
      ((glue_congr ((k.trans n1).trans (c 0)) (near_refl (h.before k).start) a1 a2 r).trans (glue_refl_eq_tr (h.before k).start r))

/-- The sum of a fixed operator and a path. -/
def addLeft (Z : FredholmOp E' F') : PathNear ((ContinuousLinearEquiv.refl ℝ E').prodCongr A) ((ContinuousLinearEquiv.refl ℝ F').prodCongr Γ) (prodOp Z T) (prodOp Z S) where
  path := ⟨fun t => prodOp Z (h.path t), continuous_prodOp.comp (continuous_const.prodMk h.path.continuous)⟩
  start := (Cpt.refl Z).sum h.start
  stop := (near_id Z).sum h.stop

theorem map_addLeft (Z : FredholmOp E' F') (r₀ : Or Z) (r : Or T) : (h.addLeft Z).map (sumRay r₀ r) = sumRay r₀ (h.map r) := by
  obtain ⟨o, ho, h0⟩ := h.exists_isOrn r
  have ho' : IsOrn (h.addLeft Z).path fun t => sumRay r₀ (o t) := IsOrn.sum (f := fun _ => Z) continuous_const h.path.continuous (isOrn_const r₀) ho
  rw [h.map_eq ho h0, (h.addLeft Z).map_eq ho' (((congrArg (sumRay r₀) h0).trans (congrArg (sumRay · (tr h.start r)) (tr_self (Cpt.refl Z) r₀).symm)).trans (tr_sum (Cpt.refl Z) h.start (h.addLeft Z).start r₀ r).symm)]
  exact (glue_sum (near_id Z) h.stop _ r₀ (o 1)).trans (by rw [glue_refl])

/-- **The path to the linearization of a filled section.** `P 1 = L` has the data `d` of a filler; the total gluing maps of `d` take it to `resOp ⊕ isoOp`. -/
def ofFill (P : C(I, FredholmOp E F)) (k : Cpt T (P 0)) (d : FillData (P 1).1) : PathNear d.totA d.totG T (prodOp (d.resOp (P 1).2) d.isoOp) := ⟨P, k, near_of_eq (d.tot_intertwines (P 1).2)⟩

/-- **The map is the one by the total gluing maps**: `r ↦ o' ⊕ (1 ⊗ 1*)`, `o'` the orientation which the filler gives from the orientation at the end of the path. -/
theorem map_ofFill (P : C(I, FredholmOp E F)) (k : Cpt T (P 0)) (d : FillData (P 1).1) {o : ∀ t, Or (P t)} (ho : IsOrn P o) {r : Or T} (h0 : o 0 = tr k r) : (ofFill P k d).map r = sumRay (d.orn (P 1).2 (o 1)) (unitOr d.isIso_isoOp) := by
  rw [(ofFill P k d).map_eq ho h0, d.sumRay_orn]
  exact glue_eq_conjOr _ _ _

end PathNear

end SFT.Orientation
