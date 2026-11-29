import GWMemoir.Reparam255Core
import GWMemoir.Reparam255Lift

/-!
# Theorem 2.55, part 5: the derivative of `p ↦ b_p · (· ∘ ψ_p)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.55, p. 56.

For `u ∈ E_{m+1}`, the map `p ↦ b_p · (u ∘ ψ_p) ∈ E_m` has the derivative
`q ↦ (∂_p b · q) (u ∘ ψ_p) + b_p (∂_p ψ · q)₁ ((∂_s u) ∘ ψ_p) + b_p (∂_p ψ · q)₂ ((∂_t u) ∘ ψ_p)`
(chain and product rules).  Each of the three terms is again of the form
`b' · (v ∘ ψ')` for parameters `(p, q) ∈ P × P`, applied to `u`, `∂_s u` or `∂_t u`
(`rp255_b1`, `rp255_b2`, `rp255_b3`, `rp255_Ψ1`, `rp255_T'`).

* `rp255_Hyp.d1`, `rp255_Hyp.d2`, `rp255_Hyp.d3`: the three new families satisfy the hypotheses
  `rp255_Hyp` on `B × P`.
* **`rp255_famD`**: the derivative in the sense of `FamD`.  On test functions it is the derivative
  in `L²` of `b(p, x) φ(Ψ(p, x))` (`rp255_hasFDerivAt_L2`); the lemma `rp255_lift` passes it to
  all of `E_{m+1}` and from `L²` to `E_m`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg FamC FamD IsScFam Zs Ws jSc dsW dtW inclSc)

noncomputable section

namespace GWMemoir.Reparam255

open GWMemoir.ChartChange

/-! ## 1. Values of `b · (u ∘ ψ)` -/

section Vals

variable {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openStrip)

/-- The value of `b · (u ∘ ψ)` depends only on the value of `u`. -/
lemma rp255_val_opH_congr (b : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) {k k' : ℕ} {d₁ d₂ d' : ℝ}
    {hd₁ : 0 ≤ d₁} {hd₂ : 0 ≤ d₂} (hd' : 0 ≤ d') (u : H k hd₁) (u' : H k' hd₂)
    (h : valCLM k hd₁ u = valCLM k' hd₂ u') :
    valCLM k hd' (rp255_opH hK hKs b ψ k hd₁ hd' u) =
      valCLM k' hd' (rp255_opH hK hKs b ψ k' hd₂ hd' u') := by
  by_cases hok : rp255_Ok (K := K) b ψ
  · rw [rp255_opH_of hK hKs hok, rp255_opH_of hK hKs hok]
    have e1 := ChartChange.val_op (D := rp255_cc hK hKs hok.2) hok.1.1 hok.1.2 hd' u
    have e2 := ChartChange.val_op (D := rp255_cc hK hKs hok.2) hok.1.1 hok.1.2 hd' u'
    exact e1.trans ((congrArg _ h).trans e2.symm)
  · rw [rp255_opH_not hK hKs hok, rp255_opH_not hK hKs hok]
    simp only [zero_apply, map_zero]

/-- On a test function, `b · (φ ∘ ψ)` is represented by `x ↦ b(x) φ(ψ(x))`. -/
lemma rp255_coeFn_opH_toH {b : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} (h : rp255_Ok (K := K) b ψ)
    (k : ℕ) {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    (valCLM k hd' (rp255_opH hK hKs b ψ k hd hd' (toH k hd hφ)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => b x * φ (ψ x) := by
  rw [rp255_opH_of hK hKs h]
  change (evL (rp255_cc hK hKs h.2) k hd (L0 b) (toH k hd hφ) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  filter_upwards [evL_toH (D := rp255_cc hK hKs h.2) (k := k) (hδ := hd) (Nat.zero_le k) hφ
    (good_L0 h.1.1 h.1.2)] with x hx
  rw [hx]
  show b x * pD 0 0 φ (ψ x) + 0 = b x * φ (ψ x)
  rw [add_zero]; rfl

/-- The same for any `u` whose value is the test function `φ`. -/
lemma rp255_coeFn_opH_of_val {b : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} (h : rp255_Ok (K := K) b ψ)
    {k : ℕ} {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (u : H k hd) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ)
    (hu : valCLM k hd u = (hφ.memLp 2).toLp φ) :
    (valCLM k hd' (rp255_opH hK hKs b ψ k hd hd' u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => b x * φ (ψ x) := by
  rw [rp255_val_opH_congr hK hKs b ψ hd' u (toH k hd hφ) hu]
  exact rp255_coeFn_opH_toH hK hKs h k hd hd' hφ

end Vals

/-! ## 2. The coefficients of the derivative -/

section Coef

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `∂_p Ψ(p, x) q` as a function of `((p, q), x)`. -/
def rp255_dΨ (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (z : (P × P) × (ℝ × ℝ)) : ℝ × ℝ :=
  fderiv ℝ (fun p' => Ψ (p', z.2)) z.1.1 z.1.2

/-- `((p, q), x) ↦ ∂_p b(p, x) q`. -/
def rp255_b1 (b : P × (ℝ × ℝ) → ℝ) (z : (P × P) × (ℝ × ℝ)) : ℝ :=
  rp255_dP b (z.1.1, z.2) z.1.2

/-- `((p, q), x) ↦ b(p, x) (∂_p Ψ(p, x) q)₁`. -/
def rp255_b2 (b : P × (ℝ × ℝ) → ℝ) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (z : (P × P) × (ℝ × ℝ)) : ℝ :=
  b (z.1.1, z.2) * (rp255_dΨ Ψ z).1

/-- `((p, q), x) ↦ b(p, x) (∂_p Ψ(p, x) q)₂`. -/
def rp255_b3 (b : P × (ℝ × ℝ) → ℝ) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (z : (P × P) × (ℝ × ℝ)) : ℝ :=
  b (z.1.1, z.2) * (rp255_dΨ Ψ z).2

/-- `((p, q), x) ↦ Ψ(p, x)`. -/
def rp255_Ψ1 (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (z : (P × P) × (ℝ × ℝ)) : ℝ × ℝ := Ψ (z.1.1, z.2)

lemma rp255_contDiff_dPar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : P × (ℝ × ℝ) → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ fun z : (P × P) × (ℝ × ℝ) => fderiv ℝ (fun p' => F (p', z.2)) z.1.1 z.1.2 := by
  have h1 : ContDiff ℝ ∞ (Function.uncurry fun (z : (P × P) × (ℝ × ℝ)) (p' : P) => F (p', z.2)) :=
    hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact (h1.fderiv ((contDiff_fst.comp contDiff_fst)) le_rfl).clm_apply
    (contDiff_snd.comp contDiff_fst)

lemma rp255_contDiff_base {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : P × (ℝ × ℝ) → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ fun z : (P × P) × (ℝ × ℝ) => F (z.1.1, z.2) :=
  hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)

variable {K : Set (ℝ × ℝ)} {B : Set P} {b : P × (ℝ × ℝ) → ℝ} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}

lemma rp255_Hyp.d1 (h : rp255_Hyp K B b Ψ) :
    rp255_Hyp K (B ×ˢ (univ : Set P)) (rp255_b1 b) (rp255_Ψ1 Ψ) where
  isOpen := h.isOpen.prod isOpen_univ
  smooth_b := rp255_contDiff_dPar h.smooth_b
  supp_b z hz := by
    simp only [rp255_b1]
    rw [rp255_dP_eq_zero h.supp_b (z := (z.1.1, z.2)) hz]; rfl
  smooth_Ψ := rp255_contDiff_base h.smooth_Ψ
  cond z hz := h.cond z.1 hz.1

lemma rp255_Hyp.d2 (h : rp255_Hyp K B b Ψ) :
    rp255_Hyp K (B ×ˢ (univ : Set P)) (rp255_b2 b Ψ) (rp255_Ψ1 Ψ) where
  isOpen := h.isOpen.prod isOpen_univ
  smooth_b := (rp255_contDiff_base h.smooth_b).mul
    (contDiff_fst.comp (rp255_contDiff_dPar h.smooth_Ψ))
  supp_b z hz := by simp only [rp255_b2]; rw [h.supp_b (z.1.1, z.2) hz, zero_mul]
  smooth_Ψ := rp255_contDiff_base h.smooth_Ψ
  cond z hz := h.cond z.1 hz.1

lemma rp255_Hyp.d3 (h : rp255_Hyp K B b Ψ) :
    rp255_Hyp K (B ×ˢ (univ : Set P)) (rp255_b3 b Ψ) (rp255_Ψ1 Ψ) where
  isOpen := h.isOpen.prod isOpen_univ
  smooth_b := (rp255_contDiff_base h.smooth_b).mul
    (contDiff_snd.comp (rp255_contDiff_dPar h.smooth_Ψ))
  supp_b z hz := by simp only [rp255_b3]; rw [h.supp_b (z.1.1, z.2) hz, zero_mul]
  smooth_Ψ := rp255_contDiff_base h.smooth_Ψ
  cond z hz := h.cond z.1 hz.1

/-- **The chain and product rules** for `p ↦ b(p, x) φ(Ψ(p, x))`. -/
lemma rp255_dP_mul_comp (hb : ContDiff ℝ ∞ b) (hΨ : ContDiff ℝ ∞ Ψ) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (p q : P) (x : ℝ × ℝ) :
    rp255_dP (fun z => b z * φ (Ψ z)) (p, x) q =
      rp255_b1 b ((p, q), x) * φ (Ψ (p, x)) + rp255_b2 b Ψ ((p, q), x) * Ds φ (Ψ (p, x)) +
        rp255_b3 b Ψ ((p, q), x) * Dt φ (Ψ (p, x)) := by
  have hb' : HasFDerivAt (fun p' => b (p', x)) (fderiv ℝ (fun p' => b (p', x)) p) p :=
    (((hb.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) p).hasFDerivAt
  have hΨ' : HasFDerivAt (fun p' => Ψ (p', x)) (fderiv ℝ (fun p' => Ψ (p', x)) p) p :=
    (((hΨ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) p).hasFDerivAt
  have hφ' : HasFDerivAt φ (fderiv ℝ φ (Ψ (p, x))) (Ψ (p, x)) :=
    ((hφ.differentiable (by simp)) _).hasFDerivAt
  have hd := hb'.mul (hφ'.comp p hΨ')
  simp only [rp255_dP, rp255_b1, rp255_b2, rp255_b3, rp255_dΨ]
  have hd2 : fderiv ℝ (fun p' => b (p', x) * φ (Ψ (p', x))) p = _ := hd.fderiv
  rw [hd2]
  have hv : ∀ w : ℝ × ℝ, fderiv ℝ φ (Ψ (p, x)) w = w.1 * Ds φ (Ψ (p, x)) + w.2 * Dt φ (Ψ (p, x)) := by
    intro w
    have e : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hv,
    Function.comp_apply]
  ring

end Coef

/-! ## 3. The derivative family -/

section Deriv

variable {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openStrip)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The derivative family** `T'(p, q) : E¹ → E`:
`u ↦ b₁ (u ∘ ψ_p) + b₂ ((∂_s u) ∘ ψ_p) + b₃ ((∂_t u) ∘ ψ_p)`. -/
def rp255_T' (b : P × (ℝ × ℝ) → ℝ) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (z : P × P) :
    ScOperator (Zs δ h0 hmono ℓ).shift (Zs δ h0 hmono ℓ) :=
  ((ScOperator.id _).comp ((rp255_core hK hKs ℓ δ h0 hmono (rp255_b1 b) (rp255_Ψ1 Ψ) z).comp
      (inclSc _)) +
    (ScOperator.id _).comp ((rp255_core hK hKs ℓ δ h0 hmono (rp255_b2 b Ψ) (rp255_Ψ1 Ψ) z).comp
      ((jSc δ h0 hmono ℓ).comp (dsW δ h0 hmono ℓ)))) +
  (ScOperator.id _).comp ((rp255_core hK hKs ℓ δ h0 hmono (rp255_b3 b Ψ) (rp255_Ψ1 Ψ) z).comp
      ((jSc δ h0 hmono ℓ).comp (dtW δ h0 hmono ℓ)))

variable {B : Set P} {b : P × (ℝ × ℝ) → ℝ} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}

/-- The class `IsScFam n` passes from the three coefficient families to `T'`. -/
lemma rp255_isScFam_T' {n : ℕ}
    (h1 : IsScFam n (P × P) (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) (B ×ˢ univ)
      (rp255_core hK hKs ℓ δ h0 hmono (rp255_b1 b) (rp255_Ψ1 Ψ)))
    (h2 : IsScFam n (P × P) (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) (B ×ˢ univ)
      (rp255_core hK hKs ℓ δ h0 hmono (rp255_b2 b Ψ) (rp255_Ψ1 Ψ)))
    (h3 : IsScFam n (P × P) (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) (B ×ˢ univ)
      (rp255_core hK hKs ℓ δ h0 hmono (rp255_b3 b Ψ) (rp255_Ψ1 Ψ))) :
    IsScFam n (P × P) (Zs δ h0 hmono ℓ).shift (Zs δ h0 hmono ℓ) (B ×ˢ univ)
      (rp255_T' hK hKs ℓ δ h0 hmono b Ψ) :=
  ((h1.sandwich (ScOperator.id _) (inclSc _)).add
    (h2.sandwich (ScOperator.id _) ((jSc δ h0 hmono ℓ).comp (dsW δ h0 hmono ℓ)))).add
    (h3.sandwich (ScOperator.id _) ((jSc δ h0 hmono ℓ).comp (dtW δ h0 hmono ℓ)))

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- `T'(p, q)` on a test function, as a function: `∂_p (b(p, x) φ(Ψ(p, x))) q`. -/
lemma rp255_coeFn_T'_toH (h : rp255_Hyp K B b Ψ) {p : P} (hp : p ∈ B) (q : P) (m : ℕ)
    {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    (valCLM (ℓ + m) (hdm m) (rp255_T' hK hKs ℓ δ h0 hmono b Ψ (p, q) m
        (toH (ℓ + (m + 1)) (hdm (m + 1)) hφ)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => rp255_dP (fun z => b z * φ (Ψ z)) (p, x) q := by
  have hpq : (p, q) ∈ B ×ˢ (univ : Set P) := ⟨hp, mem_univ _⟩
  have e1 := rp255_coeFn_opH_of_val hK hKs (h.d1.ok hK hpq) (hdm m) (hdm m)
    (inclH (hdm m) (hdm (m + 1)) (Nat.le_succ _) (hmono (Nat.lt_succ_self m)).le
      (toH (ℓ + (m + 1)) (hdm (m + 1)) hφ)) hφ rfl
  have e2 := rp255_coeFn_opH_of_val hK hKs (h.d2.ok hK hpq) (hdm m) (hdm m)
    (jSc δ h0 hmono ℓ m (dsW δ h0 hmono ℓ m (toH (ℓ + (m + 1)) (hdm (m + 1)) hφ))) hφ.ds (by
      show valCLM (ℓ + m) (hdm (m + 1)) (dsH (ℓ + m) (hdm (m + 1))
        (toH (ℓ + m + 1) (hdm (m + 1)) hφ)) = _
      rw [dsH_toH]; rfl)
  have e3 := rp255_coeFn_opH_of_val hK hKs (h.d3.ok hK hpq) (hdm m) (hdm m)
    (jSc δ h0 hmono ℓ m (dtW δ h0 hmono ℓ m (toH (ℓ + (m + 1)) (hdm (m + 1)) hφ))) hφ.dt (by
      show valCLM (ℓ + m) (hdm (m + 1)) (dtH (ℓ + m) (hdm (m + 1))
        (toH (ℓ + m + 1) (hdm (m + 1)) hφ)) = _
      rw [dtH_toH]; rfl)
  set u := toH (ℓ + (m + 1)) (hdm (m + 1)) hφ
  set X1 := rp255_opH hK hKs (fun x => rp255_b1 b ((p, q), x)) (fun x => rp255_Ψ1 Ψ ((p, q), x))
    (ℓ + m) (hdm m) (hdm m)
    (inclH (hdm m) (hdm (m + 1)) (Nat.le_succ _) (hmono (Nat.lt_succ_self m)).le u)
  set X2 := rp255_opH hK hKs (fun x => rp255_b2 b Ψ ((p, q), x))
    (fun x => rp255_Ψ1 Ψ ((p, q), x)) (ℓ + m) (hdm m) (hdm m)
    (jSc δ h0 hmono ℓ m (dsW δ h0 hmono ℓ m u))
  set X3 := rp255_opH hK hKs (fun x => rp255_b3 b Ψ ((p, q), x))
    (fun x => rp255_Ψ1 Ψ ((p, q), x)) (ℓ + m) (hdm m) (hdm m)
    (jSc δ h0 hmono ℓ m (dtW δ h0 hmono ℓ m u))
  have eq : rp255_T' hK hKs ℓ δ h0 hmono b Ψ (p, q) m u = X1 + X2 + X3 := rfl
  rw [eq, map_add, map_add]
  filter_upwards [Lp.coeFn_add (valCLM (ℓ + m) (hdm m) X1 + valCLM (ℓ + m) (hdm m) X2)
      (valCLM (ℓ + m) (hdm m) X3),
    Lp.coeFn_add (valCLM (ℓ + m) (hdm m) X1) (valCLM (ℓ + m) (hdm m) X2), e1, e2, e3]
    with x a1 a2 a3 a4 a5
  rw [a1, Pi.add_apply, a2, Pi.add_apply, a4, a5,
    rp255_dP_mul_comp h.smooth_b h.smooth_Ψ hφ.smooth]
  erw [a3]
  rfl

/-- **The derivative in the parameter** (`FamD`): for `u ∈ E_{m+1}`, `p ↦ b_p · (u ∘ ψ_p) ∈ E_m`
has the derivative `q ↦ T'(p, q) u` at every `p ∈ B`. -/
theorem rp255_famD [FiniteDimensional ℝ P] (h : rp255_Hyp K B b Ψ) :
    FamD B (rp255_core hK hKs ℓ δ h0 hmono b Ψ) (rp255_T' hK hKs ℓ δ h0 hmono b Ψ) := by
  intro m ξ p hp
  set T' := rp255_T' hK hKs ℓ δ h0 hmono b Ψ with hT'
  have hS := dense_test (ℓ + (m + 1)) (hdm (m + 1))
  have hlin : ∀ p ∈ B, ∀ q₁ q₂ (w : H (ℓ + (m + 1)) (hdm (m + 1))),
      T' (p, q₁ + q₂) m w = T' (p, q₁) m w + T' (p, q₂) m w := by
    intro p hp q₁ q₂ w
    refine hS.induction (P := fun w => T' (p, q₁ + q₂) m w = T' (p, q₁) m w + T' (p, q₂) m w)
      ?_ (isClosed_eq (T' _ m).continuous ((T' _ m).continuous.add (T' _ m).continuous)) w
    rintro _ ⟨φ, hφ, rfl⟩
    refine valCLM_injective (m := ℓ + m) (hδ := hdm m)
      ((Lp.ext ?_).trans (map_add (valCLM (ℓ + m) (hdm m)) _ _).symm)
    filter_upwards [rp255_coeFn_T'_toH hK hKs ℓ δ h0 hmono h hp (q₁ + q₂) m hφ,
      rp255_coeFn_T'_toH hK hKs ℓ δ h0 hmono h hp q₁ m hφ,
      rp255_coeFn_T'_toH hK hKs ℓ δ h0 hmono h hp q₂ m hφ,
      Lp.coeFn_add (valCLM (ℓ + m) (hdm m) (T' (p, q₁) m (toH _ _ hφ)))
        (valCLM (ℓ + m) (hdm m) (T' (p, q₂) m (toH _ _ hφ)))] with x e1 e2 e3 e4
    rw [e1, e4, Pi.add_apply, e2, e3, map_add]
  have hsmul : ∀ p ∈ B, ∀ (c : ℝ) q (w : H (ℓ + (m + 1)) (hdm (m + 1))),
      T' (p, c • q) m w = c • T' (p, q) m w := by
    intro p hp c q w
    refine hS.induction (P := fun w => T' (p, c • q) m w = c • T' (p, q) m w)
      ?_ (isClosed_eq (T' _ m).continuous ((T' _ m).continuous.const_smul c)) w
    rintro _ ⟨φ, hφ, rfl⟩
    refine valCLM_injective (m := ℓ + m) (hδ := hdm m)
      ((Lp.ext ?_).trans (map_smul (valCLM (ℓ + m) (hdm m)) c _).symm)
    filter_upwards [rp255_coeFn_T'_toH hK hKs ℓ δ h0 hmono h hp (c • q) m hφ,
      rp255_coeFn_T'_toH hK hKs ℓ δ h0 hmono h hp q m hφ,
      Lp.coeFn_smul c (valCLM (ℓ + m) (hdm m) (T' (p, q) m (toH _ _ hφ)))] with x e1 e2 e3
    rw [e1, e3, Pi.smul_apply, e2, map_smul]
  have hGc : ContinuousOn (fun z : (P × P) × H (ℓ + (m + 1)) (hdm (m + 1)) => T' z.1 m z.2)
      ((B ×ˢ univ) ×ˢ univ) :=
    (rp255_isScFam_T' hK hKs ℓ δ h0 hmono (n := 0) (rp255_famC hK hKs ℓ δ h0 hmono h.d1)
      (rp255_famC hK hKs ℓ δ h0 hmono h.d2) (rp255_famC hK hKs ℓ δ h0 hmono h.d3)) m
  have key := rp255_lift (P := P) (Xs := H (ℓ + (m + 1)) (hdm (m + 1))) (Y := H (ℓ + m) (hdm m))
    (Z := Lp ℝ 2 cyl) (valCLM (ℓ + m) (hdm m)) valCLM_injective h.isOpen
    (fun p' => (rp255_core hK hKs ℓ δ h0 hmono b Ψ p' m).comp ((Zs δ h0 hmono ℓ).incl m))
    (fun z => T' z m) hGc hlin hsmul hS ?_ ξ p hp
  · obtain ⟨L, hL, hLq⟩ := key
    exact ⟨L, hL, hLq⟩
  rintro _ ⟨φ, hφ, rfl⟩ p hp
  let Lq : P →ₗ[ℝ] Lp ℝ 2 cyl :=
    { toFun := fun q => valCLM (ℓ + m) (hdm m) (T' (p, q) m (toH _ _ hφ))
      map_add' := fun q₁ q₂ => by
        simp only; rw [hlin p hp]; exact map_add (valCLM (ℓ + m) (hdm m)) _ _
      map_smul' := fun c q => by
        simp only; rw [hsmul p hp]; exact map_smul (valCLM (ℓ + m) (hdm m)) c _ }
  refine ⟨LinearMap.toContinuousLinearMap Lq, ?_, fun q => rfl⟩
  refine rp255_hasFDerivAt_L2 hK (G := fun z => b z * φ (Ψ z))
    (h.smooth_b.mul (hφ.smooth.comp h.smooth_Ψ))
    (fun z hz => by rw [h.supp_b z hz, zero_mul]) ?_ _ ?_
  · filter_upwards [h.isOpen.mem_nhds hp] with p' hp'
    exact rp255_coeFn_opH_of_val hK hKs (h.ok hK hp') (hdm m) (hdm m) _ hφ rfl
  · intro q
    exact rp255_coeFn_T'_toH hK hKs ℓ δ h0 hmono h hp q m hφ

end Deriv

end GWMemoir.Reparam255
