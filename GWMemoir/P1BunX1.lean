import GWMemoir.P1BunY14
import GWMemoir.P1NN64

/-!
# Multiplication by functions of a section on a neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (pp. 57–58) and Theorem 5.1 with (M3) (pp. 135–147).

For a smooth `F : ℝᴺ → ℝ`, a constant `c ∈ ℝᴺ` and `w ∈ (H^{3+m,δ_m}(ℝ × S¹))ᴺ`, the function
`F(c + w)` is `F(c)` plus an element of `H^{3+m,δ_m}`, and

  `(c, w, φ) ↦ F(c + w) · φ`,   `φ ∈ H^{2+m',δ_{m'}}`, `m' ≤ m + 1`,

is `C^∞` on all levels.  Hence it is sc-smooth in all variables together with its `[1]`-part.  This
is the action, on the forms on a neck, of the derivative of a change of the target along a section
with an asymptotic constant.

## Main results

* `p1bxMuL`: the multiplication on the levels; `contDiff_p1bxMuL`, `p1bxMuL_toBase`;
* **`p1bxMu`**: the multiplication for given `(c, w)`, a continuous linear map; **`p1bxMu_val`**;
* **`p1bxMu_fib`**: at an sc-smooth argument `u ↦ (c(u), w(u))` it is a family `P1BvFib`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Mul

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {N : ℕ}

/-- **Sections on a neck with an asymptotic constant**: `ℝᴺ ⊕ (H^{3+m,δ_m})ᴺ`. -/
abbrev p1bxCW (N : ℕ) : ScBanach :=
  (ScBanach.const (Fin N → ℝ)).prod (finPiSc fun _ : Fin N => Zs δ h0 hmono 3)

local notation "CW" => p1bxCW δ h0 hmono N
local notation "Z2" => Zs δ h0 hmono 2

variable {F : (Fin N → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)

/-- The part of `F(c + w)` in `H^{3+n,δ_n}`. -/
def p1bxR (n : ℕ) (q : (CW) n) : H (3 + n) (δ_nonneg δ h0 hmono n) :=
  SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + n) (δ_nonneg δ h0 hmono n) hF
    (q.1 : Fin N → ℝ) fun i => q.2 i

/-- **The multiplication on the levels `(n, n')`**, `n' ≤ n + 1`. -/
def p1bxMuL (n n' : ℕ) (h : n' ≤ n + 1) (q : (CW) n) (φ : H (2 + n') (δ_nonneg δ h0 hmono n')) :
    H (2 + n') (δ_nonneg δ h0 hmono n') :=
  F (q.1 : Fin N → ℝ) • φ + p1buC_mul δ h0 hmono n n' h (p1bxR δ h0 hmono hF n q) φ

lemma p1bxCW_toBase (n : ℕ) (q : (CW) n) :
    (CW).toBase n q = ((q.1 : Fin N → ℝ), fun i => (Zs δ h0 hmono 3).toBase n (q.2 i)) := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]
  exact Prod.ext rfl (finPiScale_toBase (fun _ : Fin N => (Zs δ h0 hmono 3).toScScale) n q.2)

lemma contDiff_p1bxR (n : ℕ) : ContDiff ℝ ∞ (p1bxR δ h0 hmono hF n) := by
  exact p1ndt_contDiff_shiftComp δ h0 hmono n hF
    (E := (Fin N → ℝ) × (Fin N → H (3 + n) (δ_nonneg δ h0 hmono n)))
    (c := fun q => q.1) (r := fun q => q.2) contDiff_fst contDiff_snd

theorem contDiff_p1bxMuL (n n' : ℕ) (h : n' ≤ n + 1) :
    ContDiff ℝ ∞ fun p : (CW) n × (Z2) n' => p1bxMuL δ h0 hmono hF n n' h p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : (CW) n × (Z2) n' => F (p.1.1 : Fin N → ℝ) :=
    hF.comp (contDiff_fst.comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun p : (CW) n × (Z2) n' =>
      p1buC_mul δ h0 hmono n n' h (p1bxR δ h0 hmono hF n p.1) :=
    (p1buC_mul δ h0 hmono n n' h).contDiff.comp ((contDiff_p1bxR δ h0 hmono hF n).comp contDiff_fst)
  exact (h1.smul contDiff_snd).add (h2.clm_apply contDiff_snd)

/-- **The values of the multiplication.** -/
theorem val_p1bxMuL (n n' : ℕ) (h : n' ≤ n + 1) (q : (CW) n) (φ : (Z2) n') :
    (valCLM (2 + n') (δ_nonneg δ h0 hmono n') (p1bxMuL δ h0 hmono hF n n' h q φ) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fun x => F ((q.1 : Fin N → ℝ) + fun i =>
        (valCLM (3 + n) (δ_nonneg δ h0 hmono n) (q.2 i) : ℝ × ℝ → ℝ) x) *
          (valCLM (2 + n') (δ_nonneg δ h0 hmono n') φ : ℝ × ℝ → ℝ) x := by
  have e : valCLM (2 + n') (δ_nonneg δ h0 hmono n') (p1bxMuL δ h0 hmono hF n n' h q φ) =
      F (q.1 : Fin N → ℝ) • valCLM (2 + n') (δ_nonneg δ h0 hmono n') φ +
        valCLM (2 + n') (δ_nonneg δ h0 hmono n')
          (p1buC_mul δ h0 hmono n n' h (p1bxR δ h0 hmono hF n q) φ) :=
    (map_add (valCLM (2 + n') (δ_nonneg δ h0 hmono n')) _ _).trans
      (congrArg (· + _) (map_smul (valCLM (2 + n') (δ_nonneg δ h0 hmono n')) _ _))
  rw [e]
  filter_upwards [Lp.coeFn_add (F (q.1 : Fin N → ℝ) • valCLM (2 + n') (δ_nonneg δ h0 hmono n') φ)
      (valCLM (2 + n') (δ_nonneg δ h0 hmono n')
        (p1buC_mul δ h0 hmono n n' h (p1bxR δ h0 hmono hF n q) φ)),
    Lp.coeFn_smul (F (q.1 : Fin N → ℝ)) (valCLM (2 + n') (δ_nonneg δ h0 hmono n') φ),
    val_p1buC_mul δ h0 hmono n n' h (p1bxR δ h0 hmono hF n q) φ,
    SobCompN.sobCompN_val_compShift (by omega : 3 ≤ 3 + n) (δ_nonneg δ h0 hmono n) hF
      (q.1 : Fin N → ℝ) fun i => q.2 i] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  have h3' : (valCLM (2 + n') (δ_nonneg δ h0 hmono n')
      (p1buC_mul δ h0 hmono n n' h (p1bxR δ h0 hmono hF n q) φ) : ℝ × ℝ → ℝ) x =
      H.val (p1bxR δ h0 hmono hF n q) x * H.val φ x := h3
  have h4' : (H.val (p1bxR δ h0 hmono hF n q) : ℝ × ℝ → ℝ) x = F ((q.1 : Fin N → ℝ) + fun i =>
        (valCLM (3 + n) (δ_nonneg δ h0 hmono n) (q.2 i) : ℝ × ℝ → ℝ) x) - F q.1 := h4
  rw [h3', h4']
  change _ + _ * (valCLM (2 + n') (δ_nonneg δ h0 hmono n') φ : ℝ × ℝ → ℝ) x = _
  ring

/-- **The maps on the levels agree along the inclusions.** -/
theorem p1bxMuL_toBase (n n' : ℕ) (h : n' ≤ n + 1) (q : (CW) n) (φ : (Z2) n') :
    (Z2).toBase n' (p1bxMuL δ h0 hmono hF n n' h q φ) =
      p1bxMuL δ h0 hmono hF 0 0 (by omega) ((CW).toBase n q) ((Z2).toBase n' φ) := by
  refine valCLM_injective (m := 2) (hδ := δ_nonneg δ h0 hmono 0) (Lp.ext ?_)
  have e1 : valCLM 2 (δ_nonneg δ h0 hmono 0) ((Z2).toBase n' (p1bxMuL δ h0 hmono hF n n' h q φ)) =
      valCLM (2 + n') (δ_nonneg δ h0 hmono n') (p1bxMuL δ h0 hmono hF n n' h q φ) :=
    val_toBaseOff 2 δ h0 hmono n' _
  have e2 : valCLM 2 (δ_nonneg δ h0 hmono 0) ((Z2).toBase n' φ) =
      valCLM (2 + n') (δ_nonneg δ h0 hmono n') φ := val_toBaseOff 2 δ h0 hmono n' _
  have e3 : ∀ i, valCLM 3 (δ_nonneg δ h0 hmono 0) ((Zs δ h0 hmono 3).toBase n (q.2 i)) =
      valCLM (3 + n) (δ_nonneg δ h0 hmono n) (q.2 i) := fun i => val_toBaseOff 3 δ h0 hmono n _
  rw [e1, p1bxCW_toBase]
  filter_upwards [val_p1bxMuL δ h0 hmono hF n n' h q φ,
    val_p1bxMuL δ h0 hmono hF 0 0 (by omega) (((q.1 : Fin N → ℝ),
      fun i => (Zs δ h0 hmono 3).toBase n (q.2 i)) : (CW) 0) ((Z2).toBase n' φ)] with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  change _ = F ((q.1 : Fin N → ℝ) + fun i =>
    (valCLM 3 (δ_nonneg δ h0 hmono 0) ((Zs δ h0 hmono 3).toBase n (q.2 i)) : ℝ × ℝ → ℝ) x) *
    (valCLM 2 (δ_nonneg δ h0 hmono 0) ((Z2).toBase n' φ) : ℝ × ℝ → ℝ) x
  rw [e2]
  simp only [e3]

/-- **The multiplication by `F(c + w)`** on the forms, for `q = (c, w)`. -/
def p1bxMu (q : (CW) 0) : (Z2) 0 →L[ℝ] (Z2) 0 :=
  F (q.1 : Fin N → ℝ) • ContinuousLinearMap.id ℝ (H (2 + 0) (δ_nonneg δ h0 hmono 0)) +
    p1buC_mul δ h0 hmono 0 0 (by omega) (p1bxR δ h0 hmono hF 0 q)

lemma p1bxMu_apply (q : (CW) 0) (φ : (Z2) 0) :
    p1bxMu δ h0 hmono hF q φ = p1bxMuL δ h0 hmono hF 0 0 (by omega) q φ := rfl

/-- **The values of the multiplication by `F(c + w)`.** -/
theorem p1bxMu_val (q : (CW) 0) (φ : (Z2) 0) :
    (valCLM 2 (δ_nonneg δ h0 hmono 0) (p1bxMu δ h0 hmono hF q φ) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      F ((q.1 : Fin N → ℝ) + fun i =>
        (valCLM 3 (δ_nonneg δ h0 hmono 0) (q.2 i) : ℝ × ℝ → ℝ) x) *
          (valCLM 2 (δ_nonneg δ h0 hmono 0) φ : ℝ × ℝ → ℝ) x :=
  val_p1bxMuL δ h0 hmono hF 0 0 (by omega) q φ

/-- The multiplication has `C^∞` level maps. -/
theorem lvl_p1bxMu : LacLvl (E := (CW).prod Z2) (F := Z2)
    (fun p => p1bxMu δ h0 hmono hF p.1 p.2) := by
  have hb : ∀ m (x : ((CW).prod Z2) m), (Z2).toBase m
      (p1bxMuL δ h0 hmono hF m m (by omega) x.1 x.2) =
        (fun p : ((CW).prod Z2) 0 => p1bxMu δ h0 hmono hF p.1 p.2) (((CW).prod Z2).toBase m x) :=
    fun m x => by
      rw [ScBanach.prod_toBase]
      exact p1bxMuL_toBase δ h0 hmono hF m m _ _ _
  refine ⟨fun m x => ⟨_, hb m x⟩, fun m => ?_⟩
  rw [show levelMap (E := (CW).prod Z2) (F := Z2) (fun p => p1bxMu δ h0 hmono hF p.1 p.2) m =
    fun x : ((CW).prod Z2) m => p1bxMuL δ h0 hmono hF m m (by omega) x.1 x.2 from
      funext fun x => levelMap_eq_of_toBase_eq (hb m x)]
  exact contDiff_p1bxMuL δ h0 hmono hF m m (by omega)

/-- The multiplication of the elements of level `1`. -/
def p1bxMu₁ (p : (CW) 0 × (Z2) 1) : (Z2) 1 := p1bxMuL δ h0 hmono hF 0 1 le_rfl p.1 p.2

/-- The multiplication of the elements of level `1` has `C^∞` level maps. -/
theorem lvl_p1bxMu₁ : LacLvl (E := (CW).prod (Z2).shift) (F := (Z2).shift)
    (p1bxMu₁ δ h0 hmono hF) := by
  have hb : ∀ m (x : ((CW).prod (Z2).shift) m), (Z2).shift.toBase m
      (p1bxMuL δ h0 hmono hF m (m + 1) le_rfl x.1 x.2) =
        p1bxMu₁ δ h0 hmono hF (((CW).prod (Z2).shift).toBase m x) := fun m x => by
    rw [ScBanach.prod_toBase]
    refine (Z2).toBase_injective 1 ?_
    refine ((Z2).shift_toBase m _).symm.trans ?_
    refine (p1bxMuL_toBase δ h0 hmono hF m (m + 1) le_rfl _ _).trans ?_
    refine Eq.trans ?_ (p1bxMuL_toBase δ h0 hmono hF 0 1 le_rfl _ _).symm
    exact congrArg (p1bxMuL δ h0 hmono hF 0 0 (by omega) ((CW).toBase m x.1))
      ((Z2).shift_toBase m x.2)
  refine ⟨fun m x => ⟨_, hb m x⟩, fun m => ?_⟩
  rw [show levelMap (E := (CW).prod (Z2).shift) (F := (Z2).shift) (p1bxMu₁ δ h0 hmono hF) m =
    fun x : ((CW).prod (Z2).shift) m => p1bxMuL δ h0 hmono hF m (m + 1) le_rfl x.1 x.2 from
      funext fun x => levelMap_eq_of_toBase_eq (hb m x)]
  exact contDiff_p1bxMuL δ h0 hmono hF m (m + 1) le_rfl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

/-- **The multiplication at an sc-smooth argument is a family of fibre maps.** -/
theorem p1bxMu_fib {G : Set ((parDom V W) 0)} (hG : IsOpen G) {m : (parDom V W) 0 → (CW) 0}
    (hm : IsScSmooth (E := parDom V W) (F := CW) G m) :
    P1BvFib (X := Z2) (Y := Z2) G fun u => p1bxMu δ h0 hmono hF (m u) := by
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  have key : ∀ {X' : ScBanach}, IsScSmooth (E := (parDom V W).prod X')
      (F := (CW).prod X') (G ×ˢ univ) fun p => (m p.1, p.2) := fun {X'} =>
    (IsScSmooth.comp (P1BvFib.dom hG) hGd hm
      (((parDom V W).prodFstOp X').isScSmooth (P1BvFib.dom hG))
      fun p hp => hp.1).scPair (P1BvFib.dom hG)
        (((parDom V W).prodSndOp X').isScSmooth (P1BvFib.dom hG))
  have s0 := (lvl_p1bxMu δ h0 hmono hF).isScSmooth isOpen_univ
  have s1 := (lvl_p1bxMu₁ δ h0 hmono hF).isScSmooth isOpen_univ
  have k0 := key (X' := Z2)
  have k1 := key (X' := (Z2).shift)
  have c0 := IsScSmooth.comp (P1BvFib.dom hG) (isScDomain_univ _) s0 k0 (mapsTo_univ _ _)
  have c1 := IsScSmooth.comp (P1BvFib.dom hG) (isScDomain_univ _) s1 k1 (mapsTo_univ _ _)
  refine ⟨c0, fun p => p1bxMu₁ δ h0 hmono hF (m p.1, p.2), c1, fun u _ ζ => ?_⟩
  have h := p1bxMuL_toBase δ h0 hmono hF 0 1 le_rfl (m u) ζ
  rw [ScScale.toBase_zero] at h
  exact h

end Mul

end GWMemoir
