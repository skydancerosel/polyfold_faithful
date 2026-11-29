import GWMemoir.FilledSection
import GWMemoir.LinearModel

/-!
# Moving the centre by a smooth point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118), 4.25 (p. 121) and 4.8 (p. 104), in memoir form (`GWMemoir.FilledSection`, with
`A = 0` and `H` the whole space).

For sc-Banach spaces `E`, `F`, a map `f : E₀ → F₀` and a smooth point `p ∈ E_∞`, the translate
`g(x) = f(x + p)` (`ncMap_shift`) is the section in the chart centred at `p`.  If `f` maps every
level `E_m` into `F_m` with `C^∞` level maps (the hypotheses `hmem`, `hcd`), then:

* `ncMap_levelMap_shift`: `g_m(x) = f_m(x + p_m)`, with `p_m ∈ E_m` the lift of `p`;
* **`ncMap_isScSmooth_shift`**: `g` is sc-smooth (Proposition 1.2.4 of the book);
* `ncMap_levelDeriv_shift`, `ncMap_scDeriv_shift`: `Dg(x) = Df(x + p)` on every level;
* **`ncMap_derivOpAt_shift`**: at a smooth point the linearization of `g` as an sc-operator is
  that of `f` at the translated (smooth) point;
* **`ncMap_prop_4_7_shift`**, **`ncMap_prop_4_23_shift`**, **`ncMap_prop_4_25_shift`**:
  Propositions 4.7 and 4.23 pass from `f` to `g`, and 4.25 holds for `g` (by continuity of the
  level derivatives of `f` at `p`);
* **`ncMap_prop_4_8_of`**: for any sc-smooth `g` on `E₀`, Propositions 4.23 and 4.25 (with
  `A = 0`, `H = E₀`) give Proposition 4.8, through memoir Proposition 4.26 with `B = ker Dg(0)`
  (the proof of p. 121);
* `ncMap_transport`: the four propositions are invariant under equalities of the sc-spaces.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace GWMemoir

open Polyfold

section Shift

variable {E F : ScBanach} (f : E 0 → F 0)

/-- **The section in the chart centred at `p`**: `g(x) = f(x + p)`. -/
def ncMap_shift (p : E 0) : E 0 → F 0 := fun x => f (x + p)

variable {f} {p : E 0} (hp : p ∈ E.smooth)
variable (hmem : ∀ m (x : E m), f (E.toBase m x) ∈ range (F.toBase m))
  (hcd : ∀ m, ContDiff ℝ ∞ (levelMap f m))

include hmem hcd in
/-- `f` itself is sc-smooth. -/
theorem ncMap_isScSmooth_of : IsScSmooth univ f :=
  IsScSmooth.of_contDiffOn_levels (relOpen_of_isOpen isOpen_univ).isScDomain
    (fun m x _ => hmem m x) fun m => (hcd m).contDiffOn

include hmem hcd in
/-- The level derivative of `f` is the derivative of its level map. -/
lemma ncMap_levelDeriv_of (m : ℕ) (x : E (m + 1)) :
    levelDeriv (scDeriv univ f) m x = fderiv ℝ (levelMap f m) (E.incl m x) :=
  (ncMap_isScSmooth_of hmem hcd).isSc1.isSc1With_scDeriv.levelDeriv_eq
    (relOpen_of_isOpen isOpen_univ).isScDomain (mem_univ _)
    (((hcd m).differentiable (by simp)) _).hasFDerivAt.hasFDerivWithinAt

include hp

/-- The lift `p_m ∈ E_m` of the smooth point `p`. -/
def ncMap_lift (m : ℕ) : E m := ((E.mem_smooth_iff).1 hp m).choose

lemma ncMap_toBase_lift (m : ℕ) : E.toBase m (ncMap_lift hp m) = p :=
  ((E.mem_smooth_iff).1 hp m).choose_spec

lemma ncMap_incl_lift (m : ℕ) : E.incl m (ncMap_lift hp (m + 1)) = ncMap_lift hp m :=
  E.toBase_injective m (by rw [← E.toBase_succ, ncMap_toBase_lift, ncMap_toBase_lift])

include hmem in
lemma ncMap_mem_shift (m : ℕ) (x : E m) :
    ncMap_shift f p (E.toBase m x) ∈ range (F.toBase m) := by
  have h := hmem m (x + ncMap_lift hp m)
  rwa [map_add, ncMap_toBase_lift] at h

include hmem in
/-- **The level maps of the translate**: `g_m(x) = f_m(x + p_m)`. -/
lemma ncMap_levelMap_shift (m : ℕ) (x : E m) :
    levelMap (ncMap_shift f p) m x = levelMap f m (x + ncMap_lift hp m) := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [toBase_levelMap (hmem m _), map_add, ncMap_toBase_lift]
  rfl

include hmem hcd in
lemma ncMap_contDiff_shift (m : ℕ) : ContDiff ℝ ∞ (levelMap (ncMap_shift f p) m) := by
  rw [funext (ncMap_levelMap_shift hp hmem m)]
  exact (hcd m).comp (contDiff_id.add contDiff_const)

include hmem hcd in
/-- **The translate is sc-smooth.** -/
theorem ncMap_isScSmooth_shift : IsScSmooth univ (ncMap_shift f p) :=
  IsScSmooth.of_contDiffOn_levels (relOpen_of_isOpen isOpen_univ).isScDomain
    (fun m x _ => ncMap_mem_shift hp hmem m x) fun m => (ncMap_contDiff_shift hp hmem hcd m).contDiffOn

include hmem hcd in
/-- **The level derivative of the translate**: `Dg_m(x) = Df_m(x + p)`. -/
theorem ncMap_levelDeriv_shift (m : ℕ) (x : E (m + 1)) :
    levelDeriv (scDeriv univ (ncMap_shift f p)) m x =
      levelDeriv (scDeriv univ f) m (x + ncMap_lift hp (m + 1)) := by
  rw [ncMap_levelDeriv_of hmem hcd, map_add, ncMap_incl_lift]
  refine (ncMap_isScSmooth_shift hp hmem hcd).isSc1.isSc1With_scDeriv.levelDeriv_eq
    (relOpen_of_isOpen isOpen_univ).isScDomain (mem_univ _) ?_
  rw [funext (ncMap_levelMap_shift hp hmem m)]
  have h := (((hcd m).differentiable (by simp)) (E.incl m x + ncMap_lift hp m)).hasFDerivAt
  have h2 := h.comp (E.incl m x) ((hasFDerivAt_id (E.incl m x)).add_const (ncMap_lift hp m))
  simp only [id, ContinuousLinearMap.comp_id] at h2
  exact h2.hasFDerivWithinAt

include hmem hcd in
theorem ncMap_scDeriv_shift (x : E 1) :
    scDeriv univ (ncMap_shift f p) x = scDeriv univ f (x + ncMap_lift hp 1) := by
  have h := ncMap_levelDeriv_shift hp hmem hcd 0 x
  rwa [levelDeriv_zero, levelDeriv_zero] at h

lemma ncMap_smoothLvl_add {m : ℕ} {x : E m} (hs : x ∈ E.smoothLvl m) :
    x + ncMap_lift hp m ∈ E.smoothLvl m := by
  change E.toBase m (x + ncMap_lift hp m) ∈ E.smooth
  rw [map_add, ncMap_toBase_lift]
  exact E.smooth.add_mem hs hp

include hmem hcd in
/-- **The linearization of the translate at a smooth point** is that of `f` at the translated
point. -/
theorem ncMap_derivOpAt_shift (hf : IsScSmooth univ f) (hg : IsScSmooth univ (ncMap_shift f p))
    {x : E 1} (hx : x ∈ E.lvlSet univ 1) (hs : x ∈ E.smoothLvl 1) :
    derivOpAt hg hx hs = derivOpAt hf (show x + ncMap_lift hp 1 ∈ E.lvlSet univ 1 from mem_univ _)
      (ncMap_smoothLvl_add hp hs) :=
  ScOperator.ext_base (by rw [derivOpAt_zero, derivOpAt_zero, ncMap_scDeriv_shift hp hmem hcd])

include hmem in
/-- **Proposition 4.7 passes to the translate.** -/
theorem ncMap_prop_4_7_shift (hcd : ∀ m, ContDiff ℝ ∞ (levelMap f m)) (h : Prop_4_7 univ f) :
    Prop_4_7 univ (ncMap_shift f p) := by
  refine ⟨ncMap_isScSmooth_shift hp hmem hcd, fun m x _ hx => ?_⟩
  have e : ncMap_shift f p (E.toBase m x) = f (E.toBase m (x + ncMap_lift hp m)) := by
    rw [map_add, ncMap_toBase_lift]; rfl
  rw [e] at hx
  obtain ⟨y, hy⟩ := h.2 m (x + ncMap_lift hp m) (mem_univ _) hx
  refine ⟨y - ncMap_lift hp (m + 1), ?_⟩
  rw [map_sub, hy, map_add, ncMap_toBase_lift, ncMap_toBase_lift, add_sub_cancel_right]

include hmem hcd in
/-- **Proposition 4.25 for the translate** (`A = 0`, `H = E₀`): the level derivatives of `f` are
continuous in the operator norm at `p`. -/
theorem ncMap_prop_4_25_shift : Prop_4_25 univ (ncMap_shift f p) ⊥ ⊤ := by
  intro m lam hlam
  have hc : Continuous (fderiv ℝ (levelMap f m)) := (hcd m).continuous_fderiv (by simp)
  obtain ⟨r, hr, H⟩ := Metric.continuous_iff.1 hc (ncMap_lift hp m) lam hlam
  refine ⟨r, hr, fun a ha _ _ η _ hη _ h _ => ?_⟩
  have ha0 : a = 0 := E.toBase_injective (m + 1)
    (by rw [map_zero]; exact (Submodule.mem_bot ℝ).1 ha)
  subst ha0
  rw [zero_add, ncMap_levelDeriv_shift hp hmem hcd, ncMap_levelDeriv_shift hp hmem hcd,
    ncMap_levelDeriv_of hmem hcd, ncMap_levelDeriv_of hmem hcd, zero_add, map_add,
    ncMap_incl_lift]
  have hd := H (E.incl m η + ncMap_lift hp m) (by rwa [dist_eq_norm, add_sub_cancel_right])
  rw [dist_comm, dist_eq_norm] at hd
  calc ‖fderiv ℝ (levelMap f m) (ncMap_lift hp m) h -
        fderiv ℝ (levelMap f m) (E.incl m η + ncMap_lift hp m) h‖
      = ‖(fderiv ℝ (levelMap f m) (ncMap_lift hp m) -
          fderiv ℝ (levelMap f m) (E.incl m η + ncMap_lift hp m)) h‖ := by
        rw [sub_apply]
    _ ≤ ‖fderiv ℝ (levelMap f m) (ncMap_lift hp m) -
          fderiv ℝ (levelMap f m) (E.incl m η + ncMap_lift hp m)‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ lam * ‖h‖ := mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)

include hmem hcd in
/-- **Proposition 4.23 passes to the translate** (`A = 0`, `H = E₀`).  For bullet (3) along
`K`, the translated points lie in `K + ℝp`, again finite-dimensional and of smooth points. -/
theorem ncMap_prop_4_23_shift (hf : IsScSmooth univ f) (h : Prop_4_23 univ f ⊥ ⊤ hf)
    (hg : IsScSmooth univ (ncMap_shift f p)) : Prop_4_23 univ (ncMap_shift f p) ⊥ ⊤ hg := by
  refine ⟨⟨fun x hx hs => ?_, fun x hx hs x' hx' hs' => ?_⟩, fun m => ?_, ?_⟩
  · rw [ncMap_derivOpAt_shift hp hmem hcd hf hg]
    exact h.1.1 _ _ _
  · rw [ncMap_derivOpAt_shift hp hmem hcd hf hg, ncMap_derivOpAt_shift hp hmem hcd hf hg]
    exact h.1.2 _ _ _ _ _ _
  · refine ⟨1, one_pos, fun a _ _ => ?_⟩
    exact (((ncMap_contDiff_shift hp hmem hcd m).comp (contDiff_const.add
      (E.levelSub ⊤ m).subtypeL.contDiff)).of_le (by simp)).contDiffOn
  · intro K hK _ hKs m q q₀ hh y z hq _ hqt hH hhb hD hy hz
    set K' : Submodule ℝ (E 0) := K ⊔ Submodule.span ℝ {p}
    have hK' : FiniteDimensional ℝ K' := Submodule.finiteDimensional_sup _ _
    have hK's : K' ≤ E.smooth := sup_le hKs ((Submodule.span_singleton_le_iff_mem _ _).2 hp)
    refine h.2.2 K' hK' le_top hK's m (fun j => q j + ncMap_lift hp (m + 1))
      (q₀ + ncMap_lift hp m) hh y z (fun j => ⟨?_, mem_univ _⟩) (mem_univ _) ?_ hH hhb
      (fun j => ?_) hy hz
    · rw [map_add, ncMap_toBase_lift, bot_sup_eq]
      have hqj := (hq j).1
      rw [bot_sup_eq] at hqj
      exact K'.add_mem (Submodule.mem_sup_left hqj)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self p))
    · simp only [map_add, ncMap_incl_lift]
      exact hqt.add_const _
    · rw [← ncMap_levelDeriv_shift hp hmem hcd]
      exact hD j

end Shift

section Filled

variable {E F : ScBanach} {g : E 0 → F 0}

/-- **Propositions 4.23 and 4.25 give Proposition 4.8** (`A = 0`, `H = E₀`), by the proof of
p. 121: memoir Proposition 4.26 (the book's Theorem 3.7.1) with `B = ker Dg(0)` and its
sc-complement, the compactness condition from Proposition 4.23 (3) and the derivative condition
from Proposition 4.25. -/
theorem ncMap_prop_4_8_of (hg : IsScSmooth univ g) (h423 : Prop_4_23 univ g ⊥ ⊤ hg)
    (h425 : Prop_4_25 univ g ⊥ ⊤) : Prop_4_8 univ g := by
  have hx : (0 : E 1) ∈ E.lvlSet univ 1 := mem_univ _
  have hs : (0 : E 1) ∈ E.smoothLvl 1 := by
    change E.toBase 1 0 ∈ E.smooth
    rw [map_zero]; exact E.smooth.zero_mem
  obtain ⟨s⟩ := h423.1.1 0 hx hs
  have := s.finite_K
  have hker : LinearMap.ker (scDeriv univ g 0 : E 0 →ₗ[ℝ] F 0) ≤ s.K := by
    rw [s.ker_eq, derivOpAt_zero]
  exact ⟨hg, memoir_proposition_4_26 isOpen_univ (mem_univ _) hg h423.1.1 h423.1.2 s.splitE hker
    (compactnessCondition371_of_prop_4_23 hg E.isScSplitting_bot_top s.splitE bot_le le_top h423)
    (derivCondition371_of_prop_4_25 isOpen_univ (mem_univ _) E.isScSplitting_bot_top s.splitE
      le_top h425)⟩

end Filled

section Transport

/-- **The four propositions are invariant under equalities of the sc-spaces.** -/
theorem ncMap_transport {E E' F F' : ScBanach} (hE : E = E') (hF : F = F') {f : E 0 → F 0}
    {f' : E' 0 → F' 0} (h : HEq f f') :
    (Prop_4_7 univ f → Prop_4_7 univ f') ∧ (Prop_4_25 univ f ⊥ ⊤ → Prop_4_25 univ f' ⊥ ⊤) ∧
      (Prop_4_8 univ f → Prop_4_8 univ f') ∧
      ∀ (hf : IsScSmooth univ f) (hf' : IsScSmooth univ f'),
        Prop_4_23 univ f ⊥ ⊤ hf → Prop_4_23 univ f' ⊥ ⊤ hf' := by
  subst hE; subst hF
  obtain rfl := eq_of_heq h
  exact ⟨id, id, id, fun _ _ h => h⟩

theorem ncMap_isScSmooth_transport {E E' F F' : ScBanach} (hE : E = E') (hF : F = F')
    {f : E 0 → F 0} {f' : E' 0 → F' 0} (h : HEq f f') (hf : IsScSmooth univ f) :
    IsScSmooth univ f' := by
  subst hE; subst hF
  obtain rfl := eq_of_heq h
  exact hf

/-- Equal sc-subspaces give equal sc-spaces. -/
theorem ncMap_ofSubspace_congr {E : ScBanach} {B B' : Submodule ℝ (E 0)} (hB : B = B')
    (h : E.IsScSubspace B) (h' : E.IsScSubspace B') : E.ofSubspace h = E.ofSubspace h' := by
  subst hB; rfl

/-- Maps between sc-subspaces with the same values are heterogeneously equal. -/
theorem ncMap_heq_ofSubspace {E F : ScBanach} {B B' : Submodule ℝ (E 0)}
    {C C' : Submodule ℝ (F 0)} (hB : B = B') (hC : C = C') (h1 : E.IsScSubspace B)
    (h1' : E.IsScSubspace B') (h2 : F.IsScSubspace C) (h2' : F.IsScSubspace C')
    (f : (E.ofSubspace h1) 0 → (F.ofSubspace h2) 0) (f' : (E.ofSubspace h1') 0 → (F.ofSubspace h2') 0)
    (hv : ∀ (x : E 0) (hx : x ∈ B) (hx' : x ∈ B'),
      (f ⟨x, hx⟩).1 = (f' ⟨x, hx'⟩).1) :
    HEq f f' := by
  subst hB; subst hC
  refine heq_of_eq (funext fun x => Subtype.ext ?_)
  exact hv x.1 x.2 x.2

end Transport

end GWMemoir
