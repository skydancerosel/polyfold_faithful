import GWMemoir.P1Kr1
import GWMemoir.P1Kk16
import GWMemoir.P1Ks14

/-!
# The levels of the space of all stable maps, for every sequence of weights

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.7 (p. 7), for genus
`0`, three marked points, `Q = ℙ¹ = S²` and the class `[ℙ¹]`: the `m`-th level of `Z` consists of the
classes of the stable maps `u` of class `(m + 3, δ_m)`.

* `p1kt_restr_level`: the levels of the restriction of a chart to an open set;
* `p1kt_shr_level`, `p1kt_shr_orbit`: the levels of `Z` in the charts of a locally finite shrinking,
  that is, in the structure used in Theorem 1.12 (`GWMemoir.P1khSpace`);
* **`p1kt_levels_CT`**: all statements for the weights `p1mob8CT.δ`;
* **`p1kt_levels`**: the same for every sequence of weights.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction

/-! ## 1. The levels in the shrunk charts -/

/-- **The levels of the restriction of a chart** to a nonempty open set are the levels of the chart. -/
theorem p1kt_restr_level {C : GroupoidalCategory.{1}} (Φ : C.Uniformizer) (V : Set Φ.O) [Nonempty V]
    (hV : IsOpen V) (hs : Subsingleton Φ.G) (m : ℕ) (v : V) :
    v ∈ (p1hmRestr Φ V hV hs).P.levelSet m ↔ v.1 ∈ Φ.P.levelSet m := by
  have := Φ.P.paracompactSpace_subtype V
  have hd := MPolyfold.isScDiffeoOn_subtypeVal (P := Φ.P) hV
  exact (hd.mem_levelSet_iff (mem_univ v) m).symm

section Shr

variable {B : P1hiBase} {Q : P1hiExt B}

/-- **The levels in the charts of a shrinking `T`** of the family: a point is on level `m` if and only
if its map is of class `(3 + m, δ_m)`. -/
theorem p1kt_shr_level (hQ : P1kcNk Q) (T : P1hmShr (p1hiFam (B := B) (Q := Q))) (m : ℕ)
    (i : T.Idx) (x : (T.fam (p1hi_hG B Q) i).O) :
    x ∈ (T.fam (p1hi_hG B Q) i).P.levelSet m ↔ p1ktCls m ((T.fam (p1hi_hG B Q) i).obj x).1 :=
  (p1kt_restr_level (p1hiFam i.1) (T.V i.1) (T.isOpen i.1) (p1hi_hG B Q i.1) m x).trans
    (p1kt_fam_level hQ m i.1 x.1)

/-- **The levels of `Z` in the structure given by a shrinking `T`**, the one of Theorem 1.12: for all
transition data the class `[α]` of an object of the shrunk charts is on level `m` if and only if `α` is
of class `(3 + m, δ_m)`. -/
theorem p1kt_shr_orbit (hQ : P1kcNk Q) (T : P1hmShr (p1hiFam (B := B) (Q := Q)))
    (TD : (t4gUC _ (p1hmObR_haut (T.fam (p1hi_hG B Q))) (p1hmObR_fin _) (p1hmEx _)).TransitionData)
    (m : ℕ) (α : (t4gCat (p1hmObR (T.fam (p1hi_hG B Q)))
      (p1hmObR_haut (T.fam (p1hi_hG B Q)))).Obj) :
    (basicOf _ TD).IsLevelClass m ((t4gCat (p1hmObR (T.fam (p1hi_hG B Q)))
      (p1hmObR_haut (T.fam (p1hi_hG B Q)))).π α) ↔ p1ktCls m α.1 := by
  constructor
  · rintro ⟨⟨Ψ, hΨ⟩, q, hq, e⟩
    obtain ⟨β, i, hi, -⟩ := id hΨ
    subst hi
    obtain ⟨f⟩ := p1hm_π_iff.1 e
    exact (p1ktCls_iso f).1 ((p1kt_shr_level hQ T m i q).1 hq)
  · intro h
    obtain ⟨i, x, ⟨f⟩⟩ := T.cov (p1hi_hG B Q) ⟨α.1, p1hmObR_sub (T.fam (p1hi_hG B Q)) α.2⟩
    refine ⟨⟨p1hmEP (T.fam (p1hi_hG B Q)) i, (p1hmEP (T.fam (p1hi_hG B Q)) i).obj x, i, rfl,
      ⟨x, rfl⟩⟩, x, (p1kt_shr_level hQ T m i x).2 ((p1ktCls_iso f).1 h), p1hm_π_iff.2 ⟨f.symm⟩⟩

end Shr

/-! ## 2. The statement for the weights `p1mob8CT.δ` -/

/-- **The levels of `Z`** for the family of charts of Theorem 1.12 (`p1kr_theorem_1_12`), with the
weights `p1mob8CT.δ`.  See `p1kt_levels`. -/
theorem p1kt_levels_CT :
    (∀ (m : ℕ) (i : P1hiIdx p1hiBase0 (p1kdAll p1hiBase0)) (x : (p1hiFam i).O),
      x ∈ (p1hiFam i).P.levelSet m ↔ p1ktCls m ((p1hiFam i).obj x).1) ∧
    (∀ (TD : (p1hmUC (p1hiFam (B := p1hiBase0) (Q := p1kdAll p1hiBase0))).TransitionData) (m : ℕ)
      (α : p1hmZCat.Obj), (basicOf _ TD).IsLevelClass m (p1hmZCat.π α) ↔ p1ktCls m α.1) ∧
    ∀ (T : P1hmShr (p1hiFam (B := p1hiBase0) (Q := p1kdAll p1hiBase0)))
      (TD : (t4gUC _ (p1hmObR_haut (T.fam (p1hi_hG _ _))) (p1hmObR_fin _) (p1hmEx _)).TransitionData)
      (m : ℕ) (α : (t4gCat (p1hmObR (T.fam (p1hi_hG _ _)))
        (p1hmObR_haut (T.fam (p1hi_hG _ _)))).Obj),
      (basicOf _ TD).IsLevelClass m ((t4gCat (p1hmObR (T.fam (p1hi_hG _ _)))
        (p1hmObR_haut (T.fam (p1hi_hG _ _)))).π α) ↔ p1ktCls m α.1 :=
  have hQ := (p1kdEx_all p1hiBase0).nk
  ⟨fun m i x => p1kt_fam_level hQ m i x, fun TD m α => p1kt_orbit_level hQ TD m α,
    fun T TD m α => p1kt_shr_orbit hQ T TD m α⟩

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kt_levels_CT

/-! ## 3. Every sequence of weights -/

section Weights

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- The class of the statement for the weights `δ`. -/
lemma p1ktCls_weights (m : ℕ) (α : StableMap omS2 3 3 (p1wtT.p1zfd δ hδ)) :
    p1wtT.p1ktCls δ hδ m α ↔ P1jcReg α.dom (m + 3) (δ m) α.u := by
  change P1jcReg α.dom (3 + m) ((p1wtCT δ hδ).δ m) α.u ↔ _
  rw [p1wtCT_δ, Nat.add_comm]

/-- **The levels of the space `Z` of all stable maps** of genus `0`, with three marked points and
class `[ℙ¹]` (HWZ, Memoirs AMS 1179, Theorem 1.7 for this case): **level `m` consists of the classes of
the maps of class `(m + 3, δ_m)`**.

Let `δ` be strictly increasing with `0 < δ₀` and all `δ_m < 2π`.  `P1jcReg α.dom (m + 3) (δ m) α.u` says
that the map `u` of `α` is continuous, `H^{m+3}_loc` at the points which are not nodal, and of class
`(m + 3, δ_m)` in holomorphic polar coordinates at the nodal points; these are the conditions of
`StableMap` with these parameters.  The family of charts is the one of `p1kr_theorem_1_12_weights`.

1. The regularity of the objects is `(3, δ₀)`.
2. The class `(m + 3, δ_m)` is the same for isomorphic stable maps.
3. In every chart `Ψ_i : O_i → Z` of the family and at every point `x` of `O_i`, with any gluing
   parameters, `x` is on level `m` of the M-polyfold `O_i` if and only if the map `Ψ_i(x)` is of class
   `(m + 3, δ_m)`.
4. For all transition data and every point `z` of `Z`: `z` is on level `m`, that is, `z = [Ψ_i(x)]`
   for a point `x` of level `m` of some chart, if and only if one representative of `z` is of class
   `(m + 3, δ_m)`, and if and only if every representative is.
5. For a locally finite shrinking `T` of the family and all transition data of the shrunk charts, the
   structure of Theorem 1.12: the class of an object `α` is on level `m` if and only if `α` is of class
   `(m + 3, δ_m)`. -/
theorem p1kt_levels : p1wtT.p1zfd δ hδ = δ 0 ∧
    (∀ (m : ℕ) (α β : StableMap omS2 3 3 (p1wtT.p1zfd δ hδ)), Nonempty (α.Iso β) →
      (P1jcReg α.dom (m + 3) (δ m) α.u ↔ P1jcReg β.dom (m + 3) (δ m) β.u)) ∧
    (∀ (m : ℕ) (i : p1wtT.P1hiIdx δ hδ (p1wtT.p1hiBase0 δ hδ)
        (p1wtT.p1kdAll δ hδ (p1wtT.p1hiBase0 δ hδ))) (x : (p1wtT.p1hiFam δ hδ i).O),
      x ∈ (p1wtT.p1hiFam δ hδ i).P.levelSet m ↔
        P1jcReg ((p1wtT.p1hiFam δ hδ i).obj x).1.dom (m + 3) (δ m)
          ((p1wtT.p1hiFam δ hδ i).obj x).1.u) ∧
    (∀ (TD : (p1hmUC (p1wtT.p1hiFam δ hδ (B := p1wtT.p1hiBase0 δ hδ)
          (Q := p1wtT.p1kdAll δ hδ (p1wtT.p1hiBase0 δ hδ)))).TransitionData) (m : ℕ)
        (z : (p1wtT.p1hmZCat δ hδ).OrbitSpace),
      ((basicOf _ TD).IsLevelClass m z ↔ ∃ α : (p1wtT.p1hmZCat δ hδ).Obj,
        (p1wtT.p1hmZCat δ hδ).π α = z ∧ P1jcReg α.1.dom (m + 3) (δ m) α.1.u) ∧
      ((basicOf _ TD).IsLevelClass m z ↔ ∀ α : (p1wtT.p1hmZCat δ hδ).Obj,
        (p1wtT.p1hmZCat δ hδ).π α = z → P1jcReg α.1.dom (m + 3) (δ m) α.1.u)) ∧
    ∀ (T : P1hmShr (p1wtT.p1hiFam δ hδ (B := p1wtT.p1hiBase0 δ hδ)
        (Q := p1wtT.p1kdAll δ hδ (p1wtT.p1hiBase0 δ hδ))))
      (TD : (t4gUC _ (p1hmObR_haut (T.fam (p1wtT.p1hi_hG δ hδ _ _))) (p1hmObR_fin _)
        (p1hmEx _)).TransitionData) (m : ℕ)
      (α : (t4gCat (p1hmObR (T.fam (p1wtT.p1hi_hG δ hδ _ _)))
        (p1hmObR_haut (T.fam (p1wtT.p1hi_hG δ hδ _ _)))).Obj),
      (basicOf _ TD).IsLevelClass m ((t4gCat (p1hmObR (T.fam (p1wtT.p1hi_hG δ hδ _ _)))
        (p1hmObR_haut (T.fam (p1wtT.p1hi_hG δ hδ _ _)))).π α) ↔
        P1jcReg α.1.dom (m + 3) (δ m) α.1.u := by
  obtain ⟨h1, h2, h3⟩ := p1wtT.p1kt_levels_CT δ hδ
  have hi : ∀ (m : ℕ) (α β : StableMap omS2 3 3 (p1wtT.p1zfd δ hδ)), Nonempty (α.Iso β) →
      (P1jcReg α.dom (m + 3) (δ m) α.u ↔ P1jcReg β.dom (m + 3) (δ m) β.u) := fun m α β ⟨f⟩ =>
    (p1ktCls_weights δ hδ m α).symm.trans
      ((p1wtT.p1ktCls_iso δ hδ f).trans (p1ktCls_weights δ hδ m β))
  refine ⟨p1kh_zfd δ hδ, hi, fun m i x => (h1 m i x).trans (p1ktCls_weights δ hδ m _),
    fun TD m z => ?_, fun T TD m α => (h3 T TD m α).trans (p1ktCls_weights δ hδ m _)⟩
  have h := fun α => (h2 TD m α).trans (p1ktCls_weights δ hδ m _)
  obtain ⟨α, rfl⟩ := (p1wtT.p1hmZCat δ hδ).toGroupoidStr.surjective_π z
  refine ⟨⟨fun H => ⟨α, rfl, (h α).1 H⟩, ?_⟩, fun H β e => (h β).1 (e ▸ H), fun H =>
    (h α).2 (H α rfl)⟩
  rintro ⟨β, e, H⟩
  exact e ▸ (h β).2 H

end Weights

end GWMemoir
