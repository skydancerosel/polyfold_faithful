import GWMemoir.General.FilledCRSectionFamilies
import GWMemoir.SaQFredJVBMul

/-!
# Substitution operators on the scales of the half cylinders

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 5.7 and the proofs of
Propositions 4.20 and 4.21.  For smooth functions `α_i` on `ℝᴺ` the map

`(c, r, g) ↦ Σ_i α_i(c + r) g_i`,  `c ∈ ℝᴺ`, `r ∈ (H^{3+m, δ_m})ᴺ`, `g_i ∈ H^{2+m, δ_m}`,

is of class `C^∞` on every level and commutes with the inclusions of the levels, so it is sc-smooth
(`substMap_isScSmooth`).

* `val_substMap`: its values;
* **`isScSmooth_of_val`**: a map `w` into the scale `m ↦ H^{2+m, δ_m}` whose values are
  `Σ_i α_i(c(x) + r(x)) g_i(x)`, with `c`, `r`, `g` sc-smooth in `x`, is sc-smooth.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

section Subst

variable {N : ℕ} {ι : Type} [Fintype ι] {α : ι → (Fin N → ℝ) → ℝ}
  (hα : ∀ i, ContDiff ℝ ∞ (α i)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The scale `ℝᴺ ⊕ (H^{3+m, δ_m})ᴺ` of the arguments of the coefficients. -/
abbrev argSc (N : ℕ) : ScBanach :=
  (ScBanach.const (Fin N → ℝ)).prod (finPiSc fun _ : Fin N => Zs δ h0 hmono 3)

/-- The scale `(H^{2+m, δ_m})^ι` of the factors. -/
abbrev facSc (ι : Type) [Fintype ι] : ScBanach := finPiSc fun _ : ι => Zs δ h0 hmono 2

/-- `(c, r, g) ↦ Σ_i α_i(c + r) g_i` on level `m`. -/
def substLvl (m : ℕ) (x : ((argSc δ h0 hmono N).prod (facSc δ h0 hmono ι)) m) :
    (Zs δ h0 hmono 2) m :=
  saQJV_mulOp (by omega : 3 ≤ 3 + m) (by omega : 2 ≤ 2 + m) (by omega : 2 + m ≤ 3 + m)
    (δ_nonneg δ h0 hmono m) hα x.1 x.2

/-- **The substitution operator** `(c, r, g) ↦ Σ_i α_i(c + r) g_i`. -/
def substMap (x : ((argSc δ h0 hmono N).prod (facSc δ h0 hmono ι)) 0) : (Zs δ h0 hmono 2) 0 :=
  substLvl hα δ h0 hmono 0 x

variable {δ h0 hmono}

lemma val_substLvl (m : ℕ) (x : ((argSc δ h0 hmono N).prod (facSc δ h0 hmono ι)) m) :
    (valCLM (2 + m) (δ_nonneg δ h0 hmono m) (substLvl hα δ h0 hmono m x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => ∑ i, α i (x.1.1 + fun l => valCLM (3 + m) (δ_nonneg δ h0 hmono m) (x.1.2 l) p) *
        valCLM (2 + m) (δ_nonneg δ h0 hmono m) (x.2 i) p :=
  saQJV_val_mulOp _ _ _ _ _ _ _

/-- The values of the substitution operator. -/
lemma val_substMap (x : ((argSc δ h0 hmono N).prod (facSc δ h0 hmono ι)) 0) :
    (valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (substMap hα δ h0 hmono x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => ∑ i, α i (x.1.1 + fun l => valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (x.1.2 l) p) *
        valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (x.2 i) p :=
  val_substLvl hα 0 x

lemma substLvl_toBase (m : ℕ) (x : ((argSc δ h0 hmono N).prod (facSc δ h0 hmono ι)) m) :
    (Zs δ h0 hmono 2).toBase m (substLvl hα δ h0 hmono m x) =
      substMap hα δ h0 hmono (((argSc δ h0 hmono N).prod (facSc δ h0 hmono ι)).toBase m x) := by
  have e : ((argSc δ h0 hmono N).prod (facSc δ h0 hmono ι)).toBase m x =
      (((x.1.1, fun l => (Zs δ h0 hmono 3).toBase m (x.1.2 l)),
        fun i => (Zs δ h0 hmono 2).toBase m (x.2 i)) :
        ((argSc δ h0 hmono N).prod (facSc δ h0 hmono ι)) 0) := by
    rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.const_toBase]
    exact Prod.ext (Prod.ext rfl (finPiScale_toBase _ m x.1.2)) (finPiScale_toBase _ m x.2)
  rw [e]
  have hv : ∀ (j : ℕ) (u : (Zs δ h0 hmono j) m),
      valCLM (j + 0) (δ_nonneg δ h0 hmono 0) ((Zs δ h0 hmono j).toBase m u) =
        valCLM (j + m) (δ_nonneg δ h0 hmono m) u := fun j u => val_toBaseOff j δ h0 hmono m u
  apply valCLM_injective
  refine (hv 2 _).trans ?_
  apply Lp.ext
  filter_upwards [val_substLvl hα m x, val_substMap hα
    (((x.1.1, fun l => (Zs δ h0 hmono 3).toBase m (x.1.2 l)),
        fun i => (Zs δ h0 hmono 2).toBase m (x.2 i)) :
        ((argSc δ h0 hmono N).prod (facSc δ h0 hmono ι)) 0)] with p h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg₂ (· * ·) (congrArg (α i) (congrArg (x.1.1 + ·) (funext fun l => ?_))) ?_
  · exact (congrArg (fun f : Lp ℝ 2 cyl => f p) (hv 3 (x.1.2 l))).symm
  · exact (congrArg (fun f : Lp ℝ 2 cyl => f p) (hv 2 (x.2 i))).symm

/-- **The substitution operator is sc-smooth.** -/
theorem substMap_isScSmooth : IsScSmooth
    (univ : Set (((argSc δ h0 hmono N).prod (facSc δ h0 hmono ι)) 0)) (substMap hα δ h0 hmono) := by
  refine IsScSmooth.of_contDiffOn_levels (isScDomain_univ _)
    (fun m x _ => ⟨_, substLvl_toBase hα m x⟩) fun m => ?_
  have e : levelMap (substMap hα δ h0 hmono) m = substLvl hα δ h0 hmono m :=
    funext fun x => levelMap_eq_of_toBase_eq (substLvl_toBase hα m x)
  rw [e]
  have hM : ContDiff ℝ ∞ (saQJV_mulOp (ι := ι) (by omega : 3 ≤ 3 + m) (by omega : 2 ≤ 2 + m)
    (by omega : 2 + m ≤ 3 + m) (δ_nonneg δ h0 hmono m) hα) := saQJVCk_contDiff_mulOp _ _ _ _ _
  exact ((hM.comp contDiff_fst).clm_apply contDiff_snd).contDiffOn

include hα in
/-- **A map with the values `Σ_i α_i(c + r) g_i` is sc-smooth** when `c`, `r` and `g` are. -/
theorem isScSmooth_of_val {X : ScBanach} {U : Set (X 0)} (hU : IsScDomain X U)
    {c : X 0 → Fin N → ℝ} {r : Fin N → X 0 → (Zs δ h0 hmono 3) 0}
    {g : ι → X 0 → (Zs δ h0 hmono 2) 0} {w : X 0 → (Zs δ h0 hmono 2) 0}
    (hc : IsScSmooth (F := ScBanach.const (Fin N → ℝ)) U c)
    (hr : ∀ l, IsScSmooth U (r l)) (hg : ∀ i, IsScSmooth U (g i))
    (hw : ∀ x ∈ U, (valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (w x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => ∑ i, α i (c x + fun l => valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (r l x) p) *
        valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (g i x) p) :
    IsScSmooth U w := by
  have h1 : IsScSmooth (F := argSc δ h0 hmono N) U
      (fun x => ((c x, fun l => r l x) : (argSc δ h0 hmono N) 0)) :=
    IsScSmooth.scPair hU hc (saQJVB_isScSmooth_pi hU hr)
  have h2 : IsScSmooth (F := (argSc δ h0 hmono N).prod (facSc δ h0 hmono ι)) U
      (fun x => (((c x, fun l => r l x), fun i => g i x) :
        ((argSc δ h0 hmono N).prod (facSc δ h0 hmono ι)) 0)) :=
    IsScSmooth.scPair hU h1 (saQJVB_isScSmooth_pi hU hg)
  refine IsScSmooth.congr hU (fun x hx => ?_)
    (IsScSmooth.comp hU (isScDomain_univ _) (substMap_isScSmooth hα) h2 (mapsTo_univ _ _))
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [hw x hx, val_substMap hα (((c x, fun l => r l x), fun i => g i x) :
        ((argSc δ h0 hmono N).prod (facSc δ h0 hmono ι)) 0)] with p h1 h2
  first | exact h1.trans h2.symm | exact h2.trans h1.symm

end Subst

end GWMemoir.General
