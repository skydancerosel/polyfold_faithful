import GWMemoir.General.JFamilyCayley
import GWMemoir.General.FredholmCRSection

/-!
# The Cauchy–Riemann sections along a path of almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 and the paragraph after Remark 1.13
(pp. 9–10), with §3.6, (3.9), and §4.1, (4.1)–(4.4).

Let `J_t = J_0 (1 + χ(t) S) (1 - χ(t) S)⁻¹` be a path of almost complex structures compatible with `ω`, and
`q ↦ α_q = (S_q, j_q, M_q, D_q, u_q)` a good uniformizing family whose sections are short for every `J_t`.  The bundles `W` for the
structures `J_t` are identified with the bundle for `J_0` by the isomorphisms `ξ ↦ (1 + χ(t) S) ∘ ξ`.  The Cauchy–Riemann sections
for the structures `J_t` become one family of sections of the bundle for `J_0`,

  `s(t, q) = (1 + χ(t) S) ∘ ∂̄_{J_t} u_q = ∂̄_{J_0} u_q + χ(t) · ½ (S ∘ Tu_q + J_0 ∘ S ∘ Tu_q ∘ j_q)`,

which is affine in `χ(t)`.

## Main definitions and results

* `UniformizingDomain.bundleChange`: the isomorphism of the fibres of the bundles over a uniformizing family for two almost
  complex structures; `UniformizingDomain.liftForm_bundleChange`;
* **`PathChart`**: a good uniformizing family whose sections are short for all `J_t`; `PathChart.at`: the lifted family for `J_t`,
  over a uniformizer which does not depend on `t`;
* `PathChart.change`: the isomorphisms of the fibres for `J_{t'}` and `J_t`; `PathChart.change_change`, `PathChart.change_self`;
* **`PathChart.pathVal`**: the sections `s(t, ·)`; **`PathChart.liftForm_pathVal`**: the forms which they represent;
  `PathChart.eq_pathVal`: they are determined by these forms;
* **`PathChart.pathVal_of_eq`**: `s(t, ·) = f̂` if `J_t = J_0`; **`PathChart.trans_pathVal`**: the transitions carry the sections
  to each other; **`PathChart.pathVal_eq_zero_iff`**: `s(t, q) = 0` if and only if the section for `J_t` vanishes at `q`;
* `PathChart.pathVal_eq_change`: if `J_t = J_{t'}` then `s(t, q)` is the image of the section for `J_{t'}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

variable [T2Space Q]

open GoodData

/-! ## 1. The fibres of the bundle over a uniformizing family -/

namespace GoodData.UniformizingDomain

variable {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom} (V : D.UniformizingDomain o hβ hT)
  {J' J : AlmostComplexStructure E Q}

/-- The fibre `L(q)` and the fibre of `K̂` over `q`. -/
def fibreRead (J : AlmostComplexStructure E Q) (q : V.Space) :
    (V.bundleData J).rep.L q ≃L[ℝ] hatFibre J (par q) 0 :=
  ContinuousLinearEquiv.equivOfInverse
    (((ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := D.Fu J 0) : ULift.{1} (D.Fu J 0) →L[ℝ] D.Fu J 0).comp
      ((V.bundleData J).rep.L q).subtypeL).codRestrict (hatFibre J (par q) 0) fun w =>
        (mem_bundleData_L q w.1).1 w.2)
    (((ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := D.Fu J 0)).symm : D.Fu J 0 →L[ℝ] ULift.{1} (D.Fu J 0)).comp
      (hatFibre J (par q) 0).subtypeL |>.codRestrict ((V.bundleData J).rep.L q) fun w =>
        (mem_bundleData_L q _).2 w.2)
    (fun _ => rfl) fun _ => rfl

lemma fibreRead_val (q : V.Space) (w : (V.bundleData J).rep.L q) : (V.fibreRead J q w).1 = w.1.down := rfl

variable (hU' : D.IsShort J') (hU : D.IsShort J) (B : ComplexIso J' J)

/-- **The isomorphism of the fibres over `q` of the bundles for `J'` and for `J`**: `ξ ↦ ξ'`, `Ξ_J(q, ξ') = B ∘ Ξ_{J'}(q, ξ)`. -/
def bundleChange (q : V.Space) : (V.bundleData J').rep.L q ≃L[ℝ] (V.bundleData J).rep.L q :=
  (V.fibreRead J' q).trans ((fibreChange hT hU' hU B (par q)).trans (V.fibreRead J q).symm)

lemma bundleChange_val (q : V.Space) (w : (V.bundleData J').rep.L q) :
    (V.bundleChange hU' hU B q w).1.down = (fibreChange hT hU' hU B (par q) (V.fibreRead J' q w)).1 := rfl

theorem liftForm_bundleChange (q : V.Space) (w : (V.bundleData J').rep.L q) :
    liftForm hT (par q) (V.bundleChange hU' hU B q w).1.down =
      compForm (fun y => B.map ((fam hT (par q)).u y)) (liftForm hT (par q) w.1.down) :=
  liftForm_fibreChange hT hU' hU B (par q) (V.fibreRead J' q w)

include hU in
/-- An element of `L(q)` is determined by its form. -/
theorem ext_liftForm {q : V.Space} {w₁ w₂ : (V.bundleData J).rep.L q}
    (h : liftForm hT (par q) w₁.1.down = liftForm hT (par q) w₂.1.down) : w₁ = w₂ :=
  Subtype.ext (ULift.ext _ _ (eq_of_liftForm hT hU (par q) (V.fibreRead J q w₁).2 (V.fibreRead J q w₂).2 h))

lemma liftForm_crVal' (q : V.Space) :
    liftForm hT (par q) (V.crVal hU q).1.down = stableCR J (fam hT (par q)) := liftForm_fill hT hU (par q)

/-- The isomorphism depends on the field only. -/
theorem bundleChange_congr {B' : ComplexIso J' J} (h : ∀ x v, B.map x v = B'.map x v) (q : V.Space)
    (w : (V.bundleData J').rep.L q) : V.bundleChange hU' hU B q w = V.bundleChange hU' hU B' q w := by
  refine V.ext_liftForm hU ?_
  rw [liftForm_bundleChange, liftForm_bundleChange]
  funext y; ext1 v
  exact h _ _

/-- The image of the section for `J'` depends on `J'` and the field only. -/
theorem bundleChange_crVal_congr {J'' : AlmostComplexStructure E Q} (e : J' = J'') {B' : ComplexIso J'' J}
    (h : ∀ x v, B.map x v = B'.map x v) (hU'' : D.IsShort J'') (q : V.Space) :
    V.bundleChange hU' hU B q (V.crVal hU' q) = V.bundleChange hU'' hU B' q (V.crVal hU'' q) := by
  subst e; exact V.bundleChange_congr hU' hU B h q _

/-- The isomorphism for the identity. -/
theorem bundleChange_self {B : ComplexIso J J} (h : ∀ x v, B.map x v = v) (q : V.Space) (w : (V.bundleData J).rep.L q) :
    V.bundleChange hU hU B q w = w := by
  refine V.ext_liftForm hU ?_
  rw [liftForm_bundleChange]
  funext y; ext1 v
  exact h _ _

/-- The isomorphisms are compatible with composition. -/
theorem bundleChange_bundleChange {J'' : AlmostComplexStructure E Q} (hU'' : D.IsShort J'') {B' : ComplexIso J'' J'}
    {B'' : ComplexIso J'' J} (h : ∀ x v, B.map x (B'.map x v) = B''.map x v) (q : V.Space)
    (w : (V.bundleData J'').rep.L q) :
    V.bundleChange hU' hU B q (V.bundleChange hU'' hU' B' q w) = V.bundleChange hU'' hU B'' q w := by
  refine V.ext_liftForm hU ?_
  rw [liftForm_bundleChange, liftForm_bundleChange, liftForm_bundleChange]
  funext y; ext1 v
  exact h _ _

end GoodData.UniformizingDomain

open GoodData.UniformizingDomain LiftedChart

/-! ## 2. Families for a path of almost complex structures -/

variable (m δ) in
/-- **A good uniformizing family for a path `J_t`** of almost complex structures: good data `D` centred at `α` whose sections
are so short that the maps `Γ` for all `J_t` are invertible along them, the choices in the gluing, and the set `O` of
parameters. -/
structure PathChart (P : CayleyPath om) where
  α : StableMap om m 3 (δ 0)
  D : GoodData α
  short : ∀ t, D.IsShort (P.J t)
  within : D.IsWithinExpRadius
  o : NodeOrder α.dom
  β : ℝ → ℝ
  hβ : IsCutoff β
  hT : SmallDiskStructure.TorusConstituents α.dom
  V : D.UniformizingDomain o hβ hT

namespace PathChart

variable {P : CayleyPath om} (A A' : PathChart m δ P)

/-- **The lifted family for `J_t`.** -/
@[reducible] def «at» (t : ℝ) : LiftedChart om m δ (P.J t) where
  α := A.α
  D := A.D
  short := A.short t
  within := A.within
  o := A.o
  β := A.β
  hβ := A.hβ
  hT := A.hT
  V := A.V

/-- The uniformizer does not depend on `t`. -/
theorem at_unif (t t' : ℝ) : (A.at t).unif = (A.at t').unif := rfl

/-- **The isomorphism from the fibre for `J_{t'}` to the fibre for `J_t`**, `ξ ↦ (1 + χ(t) S)⁻¹ (1 + χ(t') S) ∘ ξ`. -/
def change (t' t : ℝ) (q : A.V.Space) : (A.at t').data.rep.L q ≃L[ℝ] (A.at t).data.rep.L q :=
  A.V.bundleChange (A.short t') (A.short t) (P.iso t' t) q

lemma change_change (t'' t' t : ℝ) (q : A.V.Space) (w : (A.at t'').data.rep.L q) :
    A.change t' t q (A.change t'' t' q w) = A.change t'' t q w :=
  A.V.bundleChange_bundleChange (A.short t') (A.short t) (P.iso t' t) (A.short t'') (P.iso_map_iso t'' t' t) q w

lemma change_self (t : ℝ) (q : A.V.Space) (w : (A.at t).data.rep.L q) : A.change t t q w = w :=
  A.V.bundleChange_self (A.short t) (P.iso_self t) q w

lemma change_symm (t' t : ℝ) (q : A.V.Space) (w : (A.at t).data.rep.L q) : (A.change t' t q).symm w = A.change t t' q w :=
  (A.change t' t q).symm_apply_eq.2 (by rw [change_change, change_self])

/-- **The sections `s(t, q) = (1 + χ(t) S) ∘ ∂̄_{J_t} u_q`** of the bundle for `J_0`. -/
def pathVal (t : ℝ) (q : (A.at 0).unif.O) : (A.at 0).data.rep.L q := A.change t 0 q ((A.at t).crVal q)

/-- **The form represented by `s(t, q)` is `∂̄_{J_0} u_q + χ(t) · ½ (S ∘ Tu_q + J_0 ∘ S ∘ Tu_q ∘ j_q)`.** -/
theorem liftForm_pathVal (t : ℝ) (q : A.V.Space) : liftForm A.hT (par q) (A.pathVal t q).1.down =
    stableCR (P.J 0) (fam A.hT (par q)) + P.χ t • stableCRField (P.J 0) P.S (fam A.hT (par q)) := by
  rw [← P.compForm_stableCR, ← liftForm_crVal' A.V (A.short t)]
  exact A.V.liftForm_bundleChange (A.short t) (A.short 0) (P.iso t 0) q _

/-- `s(t, q)` is determined by its form. -/
theorem eq_pathVal {t : ℝ} {q : A.V.Space} {w : (A.at 0).data.rep.L q} (h : liftForm A.hT (par q) w.1.down =
    stableCR (P.J 0) (fam A.hT (par q)) + P.χ t • stableCRField (P.J 0) P.S (fam A.hT (par q))) : w = A.pathVal t q :=
  A.V.ext_liftForm (A.short 0) (h.trans (A.liftForm_pathVal t q).symm)

/-- **If `J_t = J_{t'}`, then `s(t, q)` is the image of the section for `J_{t'}`.** -/
theorem pathVal_eq_change {t t' : ℝ} (h : P.J t = P.J t') (q : A.V.Space) :
    A.pathVal t q = A.change t' 0 q ((A.at t').crVal q) :=
  A.V.bundleChange_crVal_congr (A.short t) (A.short 0) (P.iso t 0) h (P.iso_map_congr h) (A.short t') q

/-- **If `J_t = J_0`, then `s(t, ·)` is the Cauchy–Riemann section for `J_0`.** -/
theorem pathVal_of_eq {t : ℝ} (h : P.J t = P.J 0) : A.pathVal t = (A.at 0).crVal := funext fun q =>
  (A.pathVal_eq_change h q).trans (A.change_self 0 q _)

/-- **`s(t, q) = 0` if and only if the section for `J_t` vanishes at `q`.** -/
theorem pathVal_eq_zero_iff (t : ℝ) (q : A.V.Space) : A.pathVal t q = 0 ↔ (A.at t).crVal q = 0 :=
  (A.change t 0 q).map_eq_zero_iff

variable {A A'}

/-- The isomorphisms commute with the transitions. -/
theorem trans_change (t' t : ℝ) (h : (A.at t).unif.Trans (A'.at t).unif) (w : (A.at t').data.rep.L h.src) :
    trans (A := A.at t) (A' := A'.at t) h (A.change t' t h.src w) =
      A'.change t' t h.tgt (trans (A := A.at t') (A' := A'.at t') h w) := by
  refine Subtype.ext (ULift.ext _ _ ?_)
  exact congrArg Subtype.val (fibreMap_fibreChange A.hT (A.short t') (A.short t) (P.iso t' t) A'.hT (A'.short t')
    (A'.short t) (transIso (A := A.at t) (A' := A'.at t) h) ((A.at t').fibreEquiv h.src w))

/-- **The transitions carry the sections `s(t, ·)` to each other.** -/
theorem trans_pathVal (t : ℝ) (h : (A.at 0).unif.Trans (A'.at 0).unif) :
    trans (A := A.at 0) (A' := A'.at 0) h (A.pathVal t h.src) = A'.pathVal t h.tgt :=
  (trans_change t 0 h _).trans (congrArg (A'.change t 0 h.tgt) (trans_crVal (A := A.at t) (A' := A'.at t) h))

end PathChart

end GWMemoir.General
