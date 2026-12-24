import GWMemoir.General.FredholmCRSectionTranslation

/-!
# The estimates for the filled section: dependence on the values and on the space of values

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.23, 4.25.

The statements of the three propositions for a map `f : U → F` depend only on the values of `f` on the open set `U`, and they
are carried over when `F` is replaced by an equal space.

## Main definitions and results

* `scOperatorOfEq`: the identity of equal sc-Banach spaces as an sc-operator; `subspaceOperator`: for equal subspaces;
  `subspaceOperator_val`.
* **`Prop_4_7.congr`**, **`FilledEstimates.congr`**: the estimates depend only on the values on `U`.
* **`Prop_4_7.congr_space`**, **`FilledEstimates.congr_space`**: change of the space of values.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open Polyfold

noncomputable section

namespace GWMemoir.General

open GWMemoir

section Values

variable {E F : ScBanach} {U : Set (E 0)} {f f' : E 0 → F 0} {A H : Submodule ℝ (E 0)}

/-- Proposition 4.7 depends only on the values on `U`. -/
theorem _root_.GWMemoir.Prop_4_7.congr (hU : IsScDomain E U) (h : Prop_4_7 U f) (e : EqOn f f' U) : Prop_4_7 U f' :=
  ⟨fun k => (h.1 k).congr hU e, fun m x hx hf => h.2 m x hx (by rw [e hx]; exact hf)⟩

variable (hU : IsScDomain E U) (hf : IsScSmooth U f) (hf' : IsScSmooth U f') (e : EqOn f f' U)

include hU hf e in
lemma scDeriv_eqOn_of_eqOn : EqOn (scDeriv U f') (scDeriv U f) (E.lvlSet U 1) :=
  fun _ hx => IsSc1.scDeriv_eqOn (hf.isSc1.isSc1With_scDeriv.congr e) (hU.uniqueDiffWithinAt 1) hx

include hU hf e in
lemma levelDeriv_eq_of_eqOn {m : ℕ} {x : E (m + 1)} (hx : x ∈ E.lvlSet U (m + 1)) :
    levelDeriv (scDeriv U f') m x = levelDeriv (scDeriv U f) m x := by
  refine levelDeriv_congr (scDeriv_eqOn_of_eqOn hU hf e ?_)
  change E.toBase 1 (E.shift.toBase m x) ∈ U
  rw [← E.shift_toBase]; exact hx

include hU e in
lemma derivOpAt_eq_of_eqOn {x : E 1} (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1) :
    derivOpAt hf' hx hs = derivOpAt hf hx hs :=
  isScOperator_toScOperator_congr _ _ (scDeriv_eqOn_of_eqOn hU hf e hx)

variable {hf}

include hU e in
/-- **Propositions 4.23 and 4.25 depend only on the values on `U`.** -/
theorem FilledEstimates.congr {p : E 0} {hp : p ∈ E.smooth} (h : FilledEstimates U f A H hp hf) :
    FilledEstimates U f' A H hp hf' := by
  refine ⟨fun x hx hs => ?_, fun x hx hs x' hx' hs' => ?_, fun m => ?_, ?_, fun m lam hl => ?_⟩
  · rw [derivOpAt_eq_of_eqOn hU hf hf' e]; exact h.isScFredholm _ _ _
  · rw [derivOpAt_eq_of_eqOn hU hf hf' e, derivOpAt_eq_of_eqOn hU hf hf' e]
    exact h.scIndex_eq _ _ _ _ _ _
  · obtain ⟨r, hr, hc⟩ := h.contDiffOn m
    exact ⟨r, hr, fun a hA ha => (hc a hA ha).congr fun η hη => (IsSc0.levelMap_congr e hη).symm⟩
  · intro K hK hKH hKs m p p₀ hh y z hp hp₀ hpt hH hb hD' hy hz
    refine h.compact K hK hKH hKs m p p₀ hh y z hp hp₀ hpt hH hb (fun j => ?_) hy hz
    rw [← levelDeriv_eq_of_eqOn hU hf e (hp j).2]; exact hD' j
  · obtain ⟨r, hr, hb⟩ := h.contraction m lam hl
    refine ⟨r, hr, fun a hA ha hU' η hη hη' haη k hk => ?_⟩
    rw [levelDeriv_eq_of_eqOn hU hf e hU', levelDeriv_eq_of_eqOn hU hf e haη]
    exact hb a hA ha hU' η hη hη' haη k hk

end Values

/-! ## 2. Equal spaces of values -/

/-- The identity of equal spaces. -/
def scOperatorOfEq {F F' : ScBanach} (e : F = F') : ScOperator F F' := e ▸ ScOperator.id F

section Space

variable {E F F' : ScBanach} (eF : F = F') {U : Set (E 0)} {f : E 0 → F 0} {f' : E 0 → F' 0} {A H : Submodule ℝ (E 0)}
  (hU : IsScDomain E U) (e : ∀ x ∈ U, f' x = scOperatorOfEq eF 0 (f x))

include hU e in
/-- Proposition 4.7 for equal spaces of values. -/
theorem _root_.GWMemoir.Prop_4_7.congr_space (h : Prop_4_7 U f) : Prop_4_7 U f' := by
  subst eF
  exact h.congr hU fun x hx => (e x hx).symm

include hU e in
/-- **Propositions 4.23 and 4.25 for equal spaces of values.** -/
theorem FilledEstimates.congr_space {p : E 0} {hp : p ∈ E.smooth} {hf : IsScSmooth U f} (hf' : IsScSmooth U f')
    (h : FilledEstimates U f A H hp hf) : FilledEstimates U f' A H hp hf' := by
  subst eF
  exact h.congr hU hf' fun x hx => (e x hx).symm

end Space

section Subspace

variable {S : ScBanach} {A A' A'' : Submodule ℝ (S 0)} (h : S.IsScSubspace A) (h' : S.IsScSubspace A') (h'' : S.IsScSubspace A'')

theorem ofSubspace_eq (e : A = A') : S.ofSubspace h = S.ofSubspace h' := by subst e; rfl

/-- **The identity of equal subspaces** as an sc-operator. -/
def subspaceOperator (e : A = A') : ScOperator (S.ofSubspace h) (S.ofSubspace h') :=
  scOperatorOfEq (ofSubspace_eq h h' e)

theorem subspaceOperator_val (e : A = A') (w : S.ofSubspace h 0) : (subspaceOperator h h' e 0 w).1 = w.1 := by
  subst e; rfl

theorem subspaceOperator_symm_apply (e : A = A') (w : S.ofSubspace h 0) :
    subspaceOperator h' h e.symm 0 (subspaceOperator h h' e 0 w) = w := by
  subst e; rfl

end Subspace

end GWMemoir.General
